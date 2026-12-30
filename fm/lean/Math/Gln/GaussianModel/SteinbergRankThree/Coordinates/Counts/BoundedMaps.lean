import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.MarkedConditions

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic
open Fintype (card)

variable {σ : Scale} {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] {K : Lin} [Tensor K] [Complete K] (𝒜 : Adic σ F K)
  {ι κ : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] {J : Type*}
  {P : J → Cond F ι} {Q : J → Cond F κ} {Y : J → K.Sub Unit} {s t : Set J} {d : σ → ℕ} {p q : ℝ}

theorem mem_ker_comap_sup {R : Chart ι} {e : ∀ i, κ i ↪ ι i} {C : Cond F κ} (h : IsCond C) {Z : K.Sub Unit} (o : On (↑R.sites)ᶜ Z) {x}
    (m : x ∈ 𝒜.top (R.comap e)) : x ∈ 𝒜.ker (R.comap e) C ⊔ Z ↔ x ∈ (𝒜.ker R fun x => C fun i u => x i (e i u)) ⊔ Z := by
  have := inf_sup_pow (On.indep_compl (𝒜.on_top (R.comap e)) o) (On.indep_compl (𝒜.on_ker R fun x => C fun i u => x i (e i u)) o)
  simp only [Lin.Sub.pow_unit] at this
  rw [𝒜.ker_comap R e h, this, Lin.Sub.mem_inf]
  exact and_iff_right (le_sup_left (b := Z) m)

theorem exists_map {γ : σ → Type} [∀ i, Fintype (γ i)] (R : Chart γ) (e : ∀ i, ι i ↪ γ i) (e' : ∀ i, κ i ↪ γ i)
    (T : ∀ i, (ι i → F) →ₗ[F] κ i → F) (hT : ∀ x, Moderate x → Moderate fun i => T i (x i)) :
    ∃ f : K.Map Unit Unit, ∀ x ∈ 𝒜.top (R.comap e), f x ∈ 𝒜.top (R.comap e') ∧ ∀ C, IsCond C → ∀ Z, On (↑R.sites)ᶜ Z →
      (f x ∈ 𝒜.ker (R.comap e') C ⊔ Z ↔ x ∈ (𝒜.ker (R.comap e) fun x => C fun i => T i (x i)) ⊔ Z) := by
  classical
  have b : Bounded fun i => LinearMap.toMatrix' (T i) := bounded_of_forall (by simpa using hT)
  have c := ((bounded_incl e').mul b).mul (bounded_incl (E := F) e).transpose
  refine ⟨𝒜.op R fun i => incl F (e' i) * LinearMap.toMatrix' (T i) * (incl F (e i)).transpose, fun x m => ?_⟩
  have t : x ∈ 𝒜.top R := 𝒜.ker_le_top R _ (𝒜.top_comap R e ▸ m)
  refine (and_iff_left_of_imp fun n C h Z o => ?_).2 ?_
  · rw [mem_ker_comap_sup 𝒜 h o n, mem_ker_comap_sup 𝒜 (h.linear T hT) o m, op_mem_ker_sup 𝒜 (h.pull (e' ·)) c o t]
    simp [← Matrix.mulVec_mulVec, (e' _).injective.extend_apply]
  · rw [top_comap]
    refine 𝒜.op_mem_ker R (P := fun _ => True) c ((isCond_null (ι := fun i => ↥(Set.range (e' i))ᶜ)).pull (κ := γ) fun _ u => u.1) (fun x _ _ => ?_)
      (by rwa [𝒜.ker_eq_top R (by simp)])
    refine Null.zero.congr (.of_forall fun i => funext fun u => ?_)
    simp only [← Matrix.mulVec_mulVec, incl_mulVec]
    exact (Function.extend_apply' _ (0 : γ i → F) _ u.2).symm

theorem HasSize.rk_top {γ : σ → Type} [∀ i, Fintype (γ i)] (hι : HasSize ι d p) (hγ : HasSize γ d q) (hq : 0 < q) (R : Chart γ) (e : ∀ i, ι i ↪ γ i) :
    rk (𝒜.top (R.comap e)) = rk (𝒜.top R) * (p / q) :=
  tendsto_nhds_unique (𝒜.tendsto_top_comap R e) (((hι.tendsto.div hγ.tendsto hq.ne').congr'
    ((hγ.tendsto.eventually_ne hq.ne').mono fun _ h => div_div_div_cancel_right₀ (div_ne_zero_iff.1 h).2 ..)).const_mul _)

theorem HasSize.portion_empty (hι : HasSize ι d p) : p * portion 𝒜 P Y ∅ = p := by
  obtain rfl | h := hι.nonneg.eq_or_lt
  · simp
  · simp [Coordinates.portion_empty 𝒜 hι.poly (hι.nonempty h)]

variable (hι : HasSize ι d p) (hκ : HasSize κ d q) (hs : s.Finite) (hP : ∀ a ∈ s, IsCond (P a)) (hQ : ∀ a ∈ s, IsCond (Q a))
  (T : ∀ i, (ι i → F) →ₗ[F] κ i → F) (hT : ∀ x, Moderate x → Moderate fun i => T i (x i))
include hι hκ hs hT

theorem exists_charts (Y : J → K.Sub Unit) (pos : 0 < p + q) : ∃ (R : Chart ι) (R' : Chart κ) (f : K.Map Unit Unit),
    (∀ a ∈ s, On (↑R.sites)ᶜ (Y a)) ∧ R'.sites = R.sites ∧ rk (𝒜.top R) = p / (p + q) ∧ rk (𝒜.top R') = q / (p + q) ∧
    ∀ x ∈ 𝒜.top R, f x ∈ 𝒜.top R' ∧ ∀ C, IsCond C → ∀ Z, On (↑R.sites)ᶜ Z →
      (f x ∈ 𝒜.ker R' C ⊔ Z ↔ x ∈ (𝒜.ker R fun x => C fun i => T i (x i)) ⊔ Z) := by
  have h := hι.sum hκ
  obtain ⟨R, -, t, o⟩ := exists_chart_off 𝒜 h.poly (h.nonempty pos) hs Y Set.countable_empty
  obtain ⟨f, k⟩ := exists_map 𝒜 R (fun _ => .inl) (fun _ => .inr) T hT
  exact ⟨R.comap fun _ => .inl, R.comap fun _ => .inr, f, o, rfl, by simp [hι.rk_top 𝒜 h pos, t], by simp [hκ.rk_top 𝒜 h pos, t], k⟩

include hP hQ

theorem portion_sub_le (sub : t ⊆ s) (pres : ∀ a ∈ t, ∀ x, Moderate x → P a x → Q a fun i => T i (x i))
    (refl : ∀ a ∈ s, a ∉ t → ∀ x, Moderate x → (Q a fun i => T i (x i)) → P a x) :
    p * (portion 𝒜 P Y t - portion 𝒜 P Y s) ≤ q * (portion 𝒜 Q Y t - portion 𝒜 Q Y s) := by
  obtain z | pos := (add_nonneg hι.nonneg hκ.nonneg).eq_or_lt'
  · simp [(add_eq_zero_iff_of_nonneg hι.nonneg hκ.nonneg).1 z]
  obtain ⟨R, R', f, o, e, r, r', k⟩ := exists_charts 𝒜 hι hκ hs T hT Y pos
  have o' := e ▸ o
  have ht := hs.subset sub
  have := rk_sub_le_of_map f (X := solve 𝒜 R P Y t) (X' := solve 𝒜 R P Y s) (solve_anti 𝒜 (R := R') (P := Q) (Y := Y) sub)
    (fun x m => by
      rw [mem_solve 𝒜 ht] at m ⊢
      exact ⟨(k x m.1).1, fun a n => ((k x m.1).2 _ (hQ a (sub n)) _ (o a (sub n))).2 (sup_le_sup_right (𝒜.ker_mono R (pres a n)) _ (m.2 a n))⟩)
    (fun x m h => by
      rw [mem_solve 𝒜 ‹_›] at m h ⊢
      refine ⟨m.1, fun a n => ?_⟩
      by_cases c : a ∈ t
      · exact m.2 a c
      · exact sup_le_sup_right (𝒜.ker_mono R (refl a n c)) _ (((k x m.1).2 _ (hQ a n) _ (o a n)).1 (h.2 a n)))
  rw [rk_solve 𝒜 hs hP o, rk_solve 𝒜 hs hQ o', rk_solve 𝒜 ht (fun a n => hP a (sub n)) fun a n => o a (sub n),
    rk_solve 𝒜 ht (fun a n => hQ a (sub n)) fun a n => o' a (sub n), r, r'] at this
  rw [← div_le_div_iff_of_pos_right pos]
  linear_combination this

theorem portion_le_of_reflects (refl : ∀ a ∈ s, ∀ x, Moderate x → (Q a fun i => T i (x i)) → P a x) :
    q * portion 𝒜 Q Y s ≤ p * portion 𝒜 P Y s + (q - p) := by
  have := portion_sub_le 𝒜 (Y := Y) hι hκ hs hP hQ T hT s.empty_subset nofun fun a m _ => refl a m
  rw [mul_sub, mul_sub, hι.portion_empty, hκ.portion_empty] at this
  linarith

theorem portion_le_add_share (pres : ∀ a ∈ s, ∀ x, Moderate x → P a x → Q a fun i => T i (x i)) :
    p * portion 𝒜 P Y s ≤ q * portion 𝒜 Q Y s + p * share fun x => Null fun i => T i (x i) := by
  obtain z | pos := (add_nonneg hι.nonneg hκ.nonneg).eq_or_lt'
  · simp [(add_eq_zero_iff_of_nonneg hι.nonneg hκ.nonneg).1 z]
  obtain ⟨R, R', f, o, e, r, r', k⟩ := exists_charts 𝒜 hι hκ hs T hT Y pos
  have a : f.image (solve 𝒜 R P Y s) ≤ solve 𝒜 R' Q Y s := Lin.Map.image_le_iff.2 fun x m => by
    change x ∈ solve .. at m
    change x ∈ f.preimage _
    rw [Lin.Map.mem_preimage]
    rw [mem_solve 𝒜 hs] at m ⊢
    exact ⟨(k x m.1).1, fun a n => ((k x m.1).2 _ (hQ a n) _ (o a n)).2 (sup_le_sup_right (𝒜.ker_mono R (pres a n)) _ (m.2 a n))⟩
  have b : solve 𝒜 R P Y s ⊓ f.ker ≤ 𝒜.ker R fun x => Adic.Null fun i => T i (x i) := fun x m => by
    obtain ⟨m, n⟩ := Lin.Sub.mem_inf.1 m
    simpa [show f x = 0 by simpa using n] using (k x ((mem_solve 𝒜 hs).1 m).1).2 _ isCond_null ⊥ (by simp)
  have := (f.rk_exact _).symm.trans_le (add_le_add (rk_mono b) (rk_mono a))
  rw [rk_solve 𝒜 hs hP o, rk_solve 𝒜 hs hQ (e ▸ o), 𝒜.rk_ker R (isCond_null.linear T hT), r, r'] at this
  rw [← div_le_div_iff_of_pos_right pos]
  linear_combination this

theorem portion_le_of_injective (inj : ∀ x, Moderate x → (Null fun i => T i (x i)) → Null x)
    (pres : ∀ a ∈ s, ∀ x, Moderate x → P a x → Q a fun i => T i (x i)) : p * portion 𝒜 P Y s ≤ q * portion 𝒜 Q Y s := by
  refine (portion_le_add_share 𝒜 hι hκ hs hP hQ T hT pres).trans_eq (add_eq_left.2 ?_)
  obtain rfl | h := hι.nonneg.eq_or_lt
  · simp
  obtain ⟨R, -, t⟩ := 𝒜.exists_chart hι.poly (hι.nonempty h) Set.countable_empty
  have := 𝒜.rk_ker R (isCond_null.linear T hT)
  rw [𝒜.ker_eq_bot R inj, t] at this
  exact mul_eq_zero_of_right _ (by simpa using this.symm)

theorem portion_le_of_onto {C : Cond F κ} (hC : IsCond C) (onto : ∀ y, Moderate y → C y → ∃ x, Moderate x ∧ Null fun i => T i (x i) - y i)
    (pres : ∀ a ∈ s, ∀ x, Moderate x → P a x → Q a fun i => T i (x i)) :
    p * portion 𝒜 P Y s ≤ q * portion 𝒜 Q Y s + (p - q * share C) := by
  refine (portion_le_add_share 𝒜 hι hκ hs hP hQ T hT pres).trans (add_le_add le_rfl ?_)
  obtain z | pos := (add_nonneg hι.nonneg hκ.nonneg).eq_or_lt'
  · simp [(add_eq_zero_iff_of_nonneg hι.nonneg hκ.nonneg).1 z]
  classical
  have h := hι.sum hκ
  obtain ⟨R, -, t⟩ := 𝒜.exists_chart h.poly (h.nonempty pos) Set.countable_empty
  have hG := isCond_null.linear (κ := fun i => ι i ⊕ κ i) (fun i => T i ∘ₗ .funLeft F F .inl - .funLeft F F .inr)
    fun x m => (hT _ (m.comp fun _ => .inl)).sub (m.comp fun _ => .inr)
  change IsCond fun x : ∀ i, ι i ⊕ κ i → F => Adic.Null fun i => T i (fun u => x i (.inl u)) - fun u => x i (.inr u) at hG
  have hZ := (isCond_null (E := F) (ι := κ)).pull (κ := fun i => ι i ⊕ κ i) fun _ => .inr
  have a := 𝒜.ker_le_sup R (S := fun x => C fun i u => x i (.inr u)) hG hZ fun y m c => by
    obtain ⟨x, mx, n⟩ := onto _ (m.comp _) c
    exact ⟨fun i => Sum.elim (x i) fun u => y i (.inr u), moderate_sum.2 ⟨mx, m.comp _⟩, n, by simp; exact Null.zero⟩
  have k₁ := 𝒜.top_comap_inf R (fun _ => .inl) (hG.and hZ)
  have k₂ := 𝒜.top_comap_inf R (fun _ => .inr) hG
  have k₃ := 𝒜.ker_comap R (fun _ => .inr) (isCond_null (E := F))
  have k₄ := 𝒜.ker_comap R (fun _ => .inr) hC
  have z : Adic.Null fun i (_ : κ i) => (0 : F) := Null.zero
  rw [𝒜.ker_and R hG hZ, 𝒜.ker_congr (R.comap _) (Q := fun x => Adic.Null fun i => T i (x i)) fun x _ => by
    simp [show ∀ i, ⇑(Function.Embedding.inl : ι i ↪ ι i ⊕ κ i) = .inl from fun _ => rfl, Sum.inl_injective.extend_apply, z, ← Pi.zero_def]] at k₁
  rw [𝒜.ker_eq_bot (R.comap _) fun x _ n => by
    simpa [show ∀ i, ⇑(Function.Embedding.inr : κ i ↪ ι i ⊕ κ i) = .inr from fun _ => rfl, Sum.inr_injective.extend_apply, ← Pi.zero_def] using n.neg] at k₂
  rw [𝒜.ker_eq_bot (R.comap _) fun _ _ => id] at k₃
  simp only [Function.Embedding.inr_apply] at k₃ k₄
  have key {G Z S U V : K.Sub Unit} (a : S ≤ G ⊔ Z) (b : V ⊓ G = ⊥) (c : V ⊓ Z = ⊥) : rk (U ⊓ (G ⊓ Z)) + rk (V ⊓ S) ≤ 1 - rk V := by
    have x := rk_sup_add_inf (V ⊓ S) Z
    have y := rk_sup_add_inf V G
    rw [inf_right_comm, c, bot_inf_eq] at x
    rw [b] at y
    have : rk (V ⊔ G) ≤ 1 := (rk_mono le_top).trans (by simp)
    linarith [rk_sup_add_inf G Z, rk_bot (α := K.Sub Unit), rk_mono (inf_le_right (a := U) (b := G ⊓ Z)),
      rk_mono (sup_le ((inf_le_right (a := V)).trans a) le_sup_right)]
  have := key (U := 𝒜.top (R.comap fun _ => .inl)) a k₂ k₃.symm
  rw [k₁, ← k₄, 𝒜.rk_ker _ hC, 𝒜.rk_ker _ (isCond_null.linear T hT), hι.rk_top 𝒜 h pos, hκ.rk_top 𝒜 h pos, t,
    show rk (⊤ : K.Sub Unit) = 1 by simp] at this
  field_simp at this
  linarith

end SteinbergRankThree.Coordinates
