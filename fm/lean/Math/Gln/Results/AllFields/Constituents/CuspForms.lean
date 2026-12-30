import Gln.Results.AllFields.Constituents.Defs
import Gln.Results.AllFields.ProperMotives.TwistsAndSubquotients
import Gln.Results.AllFields.Constituents.Companions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.FiniteType

namespace Parts

variable {G E : Type} [Group G] [Field E] {c r s : ℕ} {n : Fin c → ℕ}

theorem isCharacter_sum (τ : ∀ a, G →* GL (Fin (n a)) E) (μ : Fin c → ℕ) : IsCharacter fun g => ∑ a, (μ a : E) * (τ a g).val.trace := by
  have e := (Fintype.equivFin (Σ a, Fin (μ a))).symm
  obtain ⟨P, ρ, rep⟩ := IsobaricReciprocityDirectSums.st_assemble G E _ _ (fun j => n (e j).1) (fun j => τ (e j).1) rfl
  refine ⟨_, ρ, fun g => ?_⟩
  rw [((IsobaricReciprocityDirectSums.st_charpoly _ _ _ _ P).2 _ _ (rep g)).2, e.sum_comp fun x => (τ x.1 g).val.trace, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun a _ => ((Fin.sum_const (μ a) (τ a g).val.trace).trans (nsmul_eq_mul ..)).symm

variable (C : Characters G E)
include C

theorem sub_of_ne {τ : ∀ a, G →* GL (Fin (n a)) E} {μ : Fin c → ℕ} {ρ : G →* GL (Fin r) E} (e : ∀ g, (ρ g).val.trace = ∑ a, (μ a : E) * (τ a g).val.trace)
    {a} (irr : IsIrreducible (τ a)) (ne : μ a ≠ 0) : IsSubquotient (τ a) ρ := by
  obtain ⟨k, S, h⟩ := isCharacter_sum τ (Function.update μ a (μ a - 1))
  refine (C.occurs _ _ irr).2 ⟨k, S, fun g => .trans ?_ (h g)⟩
  have rest : ∑ b ∈ Finset.univ.erase a, (Function.update μ a (μ a - 1) b : ℕ) * (τ b g).val.trace = ∑ b ∈ Finset.univ.erase a, (μ b : E) * (τ b g).val.trace :=
    Finset.sum_congr rfl fun b m => by rw [Function.update_of_ne (Finset.ne_of_mem_erase m)]
  beta_reduce
  rw [e, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ (Finset.mem_univ a), rest, Function.update_self,
    Nat.cast_pred (Nat.pos_of_ne_zero ne)]
  ring

theorem sub_of_eq {τ : G →* GL (Fin s) E} {ρ : G →* GL (Fin r) E} (irr : IsIrreducible τ) (e : ∀ g, (τ g).val.trace = (ρ g).val.trace) : IsSubquotient τ ρ :=
  (C.occurs _ _ irr).2 ⟨0, 1, fun g => (sub_eq_zero.2 (e g).symm).trans (Matrix.trace_fin_zero _).symm⟩

end Parts

open Parts

theorem parts (C : St_Characters) (hodge : St_Hodge) : St_Parts := fun a ε rec H F _ _ L => by
  obtain ⟨ι₀⟩ := Etale.nonempty_ringEquiv 2
  have proper (t : Piece F) : Proper.IsSmoothProper t.e t.g := ⟨t.variety.1, t.variety.isProper⟩
  choose r ψ D m _ _ _ some side using fun t : Piece F => Complete.twists a ε rec H F t.Y t.g t.e (proper t) t.b t.m
  choose ρ coh using some
  obtain ⟨c, n, τ₀, μ, dist, used, dec⟩ := (C _ _).decompose (Fin L.length) (fun i => r (L.get i)) fun i => ρ (L.get i) 2
  replace dec i := ((C _ _).trace τ₀ (μ i) _).1 (dec i)
  have all (t : Piece F) : ∃ ν : Fin c → ℕ, t ∈ L → ∀ g, (ρ t 2 g).val.trace = ∑ x, (ν x : PadicAlgCl 2) * (τ₀ x g).val.trace := by
    by_cases mem : t ∈ L
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 mem
      exact ⟨μ i, fun _ => dec i⟩
    · exact ⟨0, fun h => (mem h).elim⟩
  choose ν sum using all
  have sub (t : Piece F) (x) := Complete.subquotients a ε rec H F t.Y t.g t.e (proper t) t.b t.m 2 _ _ ι₀ _ (τ₀ x) (coh t 2)
  have home (x) : ∃ t : Piece F, IsSubquotient (τ₀ x) (ρ t 2) := (used x).elim fun i ne => ⟨_, sub_of_ne (C _ _) (dec i) (dist x).1 ne⟩
  have system (x) : ∃ Z, Purity.IsPureSystem ε rec ι₀ (τ₀ x) Z := by
    obtain ⟨t, s⟩ := home x
    obtain ⟨_, _, _, -, y, -⟩ := sub t x s
    exact (Purity.st_pure a ε rec H F 2 _ ι₀ _ _ y.geometric.1 y.geometric.2).imp fun _ h => h.2
  choose Z hZ using system
  have cusp (x) := (hZ x).own.side.cuspidal.1 (dist x).1
  refine ⟨c, n, Z, ν, fun x => ⟨(hZ x).main, cusp x, ?_⟩, fun t mem x ne => ?_, fun ℓ _ ι => ?_⟩
  · obtain ⟨t, s⟩ := home x
    obtain ⟨_, _, _, -, y, more⟩ := sub t x s
    refine ⟨t.Y, t.g, t.e, t.b, t.m, t.variety, fun ℓ r' _ ι τ R b q => ?_⟩
    obtain ⟨τ', s', -, y'⟩ := more (dist x).1 ℓ r' ι R q
    exact Complete.Sub.trans (sub_of_eq (C _ _) (b.side.cuspidal.2 (cusp x)) ((agree (companion H (hZ x).own.side b.side)).unique (agree (companion H y y'))
      (continuous_trace b.side.geometric.1) (continuous_trace y'.geometric.1))) s'
  · have s := sub_of_ne (C _ _) (sum t mem) (dist x).1 ne
    obtain ⟨_, _, _, -, y, -⟩ := sub t x s
    have w := weight_unique (dist x).1.1 y.geometric.1 y.geometric.2 (hZ x).own.side.geometric.2
    exact ⟨w, hodge a ε rec H F t 2 _ _ ι₀ _ _ _ _ _ (coh t 2) s (dist x).1 (w ▸ (hZ x).own.side)⟩
  · choose τ geo _ q using fun x => ((hZ x).companions ℓ ι).1
    have b x := ((hZ x).companions ℓ ι).2 _ (geo x) (q x)
    have irr x := (b x).side.cuspidal.2 (cusp x)
    refine ⟨τ, fun x => ⟨irr x, fun y s => (dist x).2 y (sub_of_eq (C _ _) (dist x).1 ?_)⟩, b, fun t mem => ⟨_, ρ t ℓ, coh t ℓ, ?_⟩⟩
    · have e (g) : (τ x g).val.trace = (τ y g).val.trace := ι.injective (by rw [trace_eq, trace_eq, ((C _ _).same _ _ (irr x) (irr y)).1 s g])
      have u := agree (q x).symm
      rw [funext e] at u
      exact u.unique (agree (q y).symm) (continuous_trace (hZ x).own.side.geometric.1) (continuous_trace (hZ y).own.side.geometric.1)
    · have u := agree (companion H (side t 2 ι₀ _ (coh t 2)) (side t ℓ ι _ (coh t ℓ)))
      rw [funext (sum t mem)] at u
      exact u.unique (Agree.sum (fun x => agree (q x)) (ν t)) (continuous_trace (side t ℓ ι _ (coh t ℓ)).geometric.1)
        (continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_trace (geo x)))

end MainClauses.ArithmeticGeometry.FiniteType
