/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.Algebra.Group.Subgroup.Ker
public import TauCeti.Algebra.Group.Subgroup.Map

/-!
# Kernel equivalences for commuting squares

`MulEquiv.kerEquivOfComp` and `AddEquiv.kerEquivOfComp` restrict the horizontal
equivalences of a commuting square to the kernels of its vertical homomorphisms.
The construction combines the kernel API with `TauCeti.Subgroup.congrOfMapEq`.
-/

public section

namespace MulEquiv

variable {G G' H H' : Type*} [Group G] [Group G'] [MulOneClass H] [MulOneClass H']

/-- A commuting square of group homomorphisms with horizontal equivalences induces
an equivalence between the kernels of the vertical maps. -/
@[nospecialize, to_additive
  /-- A commuting square of additive group homomorphisms with horizontal equivalences induces
  an equivalence between the kernels of the vertical maps. -/]
def kerEquivOfComp (e : G ≃* G') (e' : H ≃* H')
    {φ : G →* H} {ψ : G' →* H'} (h : ∀ a, ψ (e a) = e' (φ a)) : φ.ker ≃* ψ.ker :=
  TauCeti.Subgroup.congrOfMapEq e (Subgroup.map_equiv_eq_of_forall_mem_iff e fun a ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, h, e'.map_eq_one_iff])

/-- The kernel equivalence acts by the forward map of the domain equivalence. -/
@[to_additive (attr := simp)]
theorem coe_kerEquivOfComp_apply (e : G ≃* G') (e' : H ≃* H')
    {φ : G →* H} {ψ : G' →* H'} (h : ∀ a, ψ (e a) = e' (φ a)) (a : φ.ker) :
    (e.kerEquivOfComp e' h a : G') = e a :=
  TauCeti.Subgroup.coe_congrOfMapEq_apply e _ a

/-- The inverse kernel equivalence acts by the inverse map of the domain equivalence. -/
@[to_additive (attr := simp)]
theorem coe_kerEquivOfComp_symm_apply (e : G ≃* G') (e' : H ≃* H')
    {φ : G →* H} {ψ : G' →* H'} (h : ∀ a, ψ (e a) = e' (φ a)) (b : ψ.ker) :
    ((e.kerEquivOfComp e' h).symm b : G) = e.symm b :=
  TauCeti.Subgroup.coe_congrOfMapEq_symm_apply e _ b

end MulEquiv
