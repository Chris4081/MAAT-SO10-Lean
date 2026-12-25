import Proj91.Anchors
import Proj91.Weights
/-! Consequences of the rational supporting planes proved in Proj91.
    The two targets share all seven planes. -/
noncomputable section
namespace Dual89.Planes
open Fock16 Purity16 FourCut Proj91
open CPair (occ)
set_option maxHeartbeats 4400000

theorem plane0 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1) :
    M x + (0.0619018*0.9485263)*Vout x ≤ 1.8342087-0.3200694*occupation x-0.1237671*(2*(occ x 0+occ x 1)-occupation x) := by
  apply weighted x hx unit (1.8342087-4*0.3200694) (0.8254843+0.0619018^2/1.8342087) 1.1664688
    (0.0619018^2/0.0149025+1/0.8254843) 1.8342087 0.0619018 0.8254843 (0.0619018^2/0.0149025) 0.0149025 0.9485263 0.3200694 0.1237671
    <;> first | exact anchor0 | norm_num [fit]

theorem plane1 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1) :
    M x + (0.1721533*0.9463192)*Vout x ≤ 1.9588586-0.3582112*occupation x-0.1344178*(2*(occ x 0+occ x 1)-occupation x) := by
  apply weighted x hx unit (1.9588586-4*0.3582112) (0.8169564+0.1721533^2/1.9588586) 1.2116029
    (0.1721533^2/0.0910254+1/0.8169564) 1.9588586 0.1721533 0.8169564 (0.1721533^2/0.0910254) 0.0910254 0.9463192 0.3582112 0.1344178
    <;> first | exact anchor1 | norm_num [fit]

theorem plane2 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1) :
    M x + (0.2523576*0.944869)*Vout x ≤ 2.0944493-0.3983887*occupation x-0.1442727*(2*(occ x 0+occ x 1)-occupation x) := by
  apply weighted x hx unit (2.0944493-4*0.3983887) (0.8108745+0.2523576^2/2.0944493) 1.2639876
    (0.2523576^2/0.1567404+1/0.8108745) 2.0944493 0.2523576 0.8108745 (0.2523576^2/0.1567404) 0.1567404 0.944869 0.3983887 0.1442727
    <;> first | exact anchor2 | norm_num [fit]

theorem plane3 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1) :
    M x + (0.2905646*0.9521544)*Vout x ≤ 2.1444627-0.4130626*occupation x-0.1274616*(2*(occ x 0+occ x 1)-occupation x) := by
  apply weighted x hx unit (2.1444627-4*0.4130626) (0.8165232+0.2905646^2/2.1444627) 1.292944
    (0.2905646^2/0.1839887+1/0.8165232) 2.1444627 0.2905646 0.8165232 (0.2905646^2/0.1839887) 0.1839887 0.9521544 0.4130626 0.1274616
    <;> first | exact anchor3 | norm_num [fit]

theorem plane4 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1) :
    M x + (0.3468434*0.9594483)*Vout x ≤ 2.2462766-0.4422835*occupation x-0.1116564*(2*(occ x 0+occ x 1)-occupation x) := by
  apply weighted x hx unit (2.2462766-4*0.4422835) (0.8230543+0.3468434^2/2.2462766) 1.3430742
    (0.3468434^2/0.2196409+1/0.8230543) 2.2462766 0.3468434 0.8230543 (0.3468434^2/0.2196409) 0.2196409 0.9594483 0.4422835 0.1116564
    <;> first | exact anchor4 | norm_num [fit]

theorem plane5 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1) :
    M x + (0.3732424*0.9623044)*Vout x ≤ 2.2961942-0.4562968*occupation x-0.1054377*(2*(occ x 0+occ x 1)-occupation x) := by
  apply weighted x hx unit (2.2961942-4*0.4562968) (0.8259595+0.3732424^2/2.2961942) 1.3672441
    (0.3732424^2/0.2361252+1/0.8259595) 2.2961942 0.3732424 0.8259595 (0.3732424^2/0.2361252) 0.2361252 0.9623044 0.4562968 0.1054377
    <;> first | exact anchor5 | norm_num [fit]

theorem plane6 (x : Space) (hx : grade 4 x) (unit : ‖x‖^2 = 1) :
    M x + (0.5037039*0.9744706)*Vout x ≤ 2.5447831-0.5240269*occupation x-0.0770159*(2*(occ x 0+occ x 1)-occupation x) := by
  apply weighted x hx unit (2.5447831-4*0.5240269) (0.8409271+0.5037039^2/2.5447831) 1.4883229
    (0.5037039^2/0.3169085+1/0.8409271) 2.5447831 0.5037039 0.8409271 (0.5037039^2/0.3169085) 0.3169085 0.9744706 0.5240269 0.0770159
    <;> first | exact anchor6 | norm_num [fit]

end Dual89.Planes
#print axioms Dual89.Planes.plane0
#print axioms Dual89.Planes.plane1
#print axioms Dual89.Planes.plane2
#print axioms Dual89.Planes.plane3
#print axioms Dual89.Planes.plane4
#print axioms Dual89.Planes.plane5
#print axioms Dual89.Planes.plane6
