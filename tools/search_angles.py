"""Exploratory search for violations of two sufficient angular bounds."""

from search_cayley import inv, normalized, np, starts, minimize

scale = np.sqrt(72 / 7)


def objective(x, mode):
    r = np.linalg.norm(x)
    y = x / r
    _, p, c, dp, dc = inv(y)
    s = -c / scale
    if mode == "cubic":
        f, grad = 1 - s, dc / scale
    else:
        f, grad = p - 3 * s * (2 - s), dp + 6 * (1 - s) * dc / scale
    return f, (grad - (grad @ y) * y) / r


def run():
    points = list(starts())
    for name in ["cubic", "arc"]:
        count = 0
        residuals = []
        flagged = 0
        best = 100.0
        for tag, z in points:
            x = z if inv(z)[2] <= 0 else -z
            sol = minimize(
                objective,
                normalized(x),
                args=(name,),
                method="L-BFGS-B",
                jac=True,
                options={"ftol": 1e-15, "gtol": 1e-10, "maxiter": 600},
            )
            y = normalized(sol.x)
            val, der = objective(y, name)
            assert np.isfinite(val) and np.isfinite(der).all()
            residuals.append(np.linalg.norm(der))
            if not sol.success:
                flagged += 1
            if sol.fun < best:
                best = sol.fun
            if sol.fun < -1e-9:
                count += 1
                if count == 1:
                    print(
                        "first violation",
                        name,
                        tag,
                        sol.fun,
                        normalized(sol.x).tolist(),
                    )
        print(
            name,
            "starts",
            len(points),
            "solver flags",
            flagged,
            "minimum",
            best,
            "below -1e-9",
            count,
        )
        print(
            "Tangent gradient norm, max and count above 1e-6",
            max(residuals),
            sum(v > 1e-6 for v in residuals),
        )
    print("Numerical tests only. A violation would concern a sufficient condition.")


if __name__ == "__main__":
    run()
