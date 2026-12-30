import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.DeepUnits

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Yoneda.Sites
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Model Model.Over NearSectionPair
open Grand.Limit (Divisors units)
open FormsAsCovers.Summit.Fibres (polars polars_mem)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P ι : Type} [Divisors P] [Countable ι] [Nonempty ι] {u v z : P → ℝ} {leg : ι → P → ℝ} {a k : ι → ℝ}

variable (u v z leg a) in
noncomputable def wanted : Bool ⊕ ι × ℤˣ × {t : ℚ // 0 < t} → P → ℝ := Sum.elim (cond · u (v - u)) fun x => (x.2.2.1 : ℝ) • u - (x.2.1.1 : ℝ) • fun p => leg x.1 p - a x.1 * z p

set_option maxHeartbeats 800000 in
theorem eventually_suited (hu : u ∈ units P) (hv : v ∈ units P) (cz : Cvx z) (cl : ∀ i, Cvx (leg i)) (a0 : ∀ i, 0 < a i) (apart : ∀ i p, min (leg i p) (z p) = 0) (s : Finset ι)
    (unit : ∀ i, (fun p => leg i p - a i * z p) ∈ units P) (k0 : 0 ≤ k) {C : ℝ} (C0 : 0 ≤ C) : letI l := C • ∑ i ∈ s, k i • leg i
    ∀ᶠ H in polars P, ∃ y W Φ : Deg H, y.1 = z ∧ W.1 = (u ⊓ v - l) ⊔ 0 ∧ Φ.1 ≤ 2 • ((u - v) ⊔ 0 + l) + -u ⊔ 0 + z ∧ ∀ {F : Type} [OpField F] {d} [NeZero d] {X : Model P d} {Y : X.Over}
      {B : Ground} {A : B.Tame tripleUltrafilter} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {N : Sites T A} {E : Y.Sheaf H} {L : Flat fun _ => E.M} {ν : Deg H → ℕ} {o}
      {R : ∀ a : Deg H, Cvx a.1 → N.Row L (a + o) (ν a)}, IsBaseLattice R →
      (∀ i, wanted u v z leg a i ⊔ 0 ∈ Deg H ∧ -wanted u v z leg a i ⊔ 0 ∈ Deg H → IsPositive N (wanted u v z leg a i)) →
      (∃ r : ℕ, X.Effective ↑(r • T.deg 1 - Φ)) →
        IsOpen (Φ - y) R ∧ ∃ β, IsSuited y W Φ R β := by
  have z0 : 0 ≤ z := fun p => (apart (Classical.arbitrary ι) p).ge.trans (min_le_right ..)
  have l0 (i) : 0 ≤ leg i := fun p => (apart i p).ge.trans (min_le_left ..)
  generalize e : C • ∑ i ∈ s, k i • leg i = l
  have cv : Cvx l := e ▸ Divisors.smul_mem C0 ((convex P).Convex.sum_mem fun i _ => Divisors.smul_mem (k0 i) (cl i))
  obtain ⟨Φ, dom⟩ := Generic.exists_dominant (A := (u - v) ⊔ 0 + l) hu (.add (.max (.of_unit (sub_mem hu hv)) .zero) cv)
    (add_nonneg le_sup_right (e ▸ smul_nonneg C0 (Finset.sum_nonneg fun i _ => smul_nonneg (k0 i) (l0 i))))
  rw [show u - ((u - v) ⊔ 0 + l) = u ⊓ v - l from funext fun p => by dsimp; grind] at dom
  have div {D} (c : Cvx D) := Tests.Space.mem_div (Y := FormsAsCovers.Near.Copy.whole P) c
  have all (i) : wanted u v z leg a i ∈ units P := by
    obtain (_ | _) | x := i; exacts [sub_mem hv hu, hu, sub_mem (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ (unit x.1))]
  have pos {D} (m : D ∈ units P) := polars_mem (div (D := D ⊔ 0) (.max (.of_unit m) .zero))
  filter_upwards [polars_mem (div cz), eventually_countable_forall.2 fun i => polars_mem (div (cl i)), polars_mem (div dom.1), polars_mem (div dom.2.1),
    eventually_countable_forall.2 fun i => (pos (all i)).and (pos (neg_mem (all i)))] with H mz ml mΦ mW mem
  refine ⟨⟨z, mz⟩, ⟨_, (add_mem_cancel_left mΦ).1 mW⟩, ⟨Φ, mΦ⟩ + ⟨z, mz⟩, rfl, rfl, add_le_add (by rw [two_nsmul]; exact dom.2.2.2.2.2) le_rfl, ?_⟩
  intro F _ d _ X Y B A _ _ S T N E L ν o R bed good base
  replace good (i) := good i (mem i)
  have first : IsPositive N u := good (.inl true)
  rw [add_sub_cancel_right]
  refine first.exists_suited (v := v) (l := C • ∑ i ∈ s, k i • (⟨leg i, ml i⟩ : Deg H)) bed (good (.inl false))
    (IsOpen.smul C0 (Finset.sum_induction _ (IsOpen · _) (fun _ _ => .add) .zero fun i _ => IsOpen.smul (k0 i) (first.isOpen_of (η := fun p => leg i p - a i * z p) bed
      (fun t p => by simpa [wanted] using good (.inr (i, 1, ⟨t, p⟩))) (cl i) (funext fun p => ?_)))) ?_ base le_sup_right (by simpa [e] using dom)
  · obtain h | h := min_eq_iff.1 (apart i p) <;> simp [h.1, l0 i p, mul_nonneg (a0 i).le (z0 p), show 0 ≤ leg i p from l0 i p]
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine inv_smul_smul₀ (a0 i).ne' (⟨z, mz⟩ : Deg H) ▸ IsOpen.smul (inv_pos.2 (a0 i)).le (first.isOpen_of (η := -fun p => leg i p - a i * z p) bed
    (fun t p => by simpa [wanted] using good (.inr (i, -1, ⟨t, p⟩))) (Divisors.smul_mem (a0 i).le cz) (funext fun p => ?_))
  obtain h | h := min_eq_iff.1 (apart i p) <;> simp [h.1, mul_nonneg (a0 i).le (z0 p), show 0 ≤ leg i p from l0 i p]

end FormsAsCovers.Summit.Prime.Yoneda.Sites
