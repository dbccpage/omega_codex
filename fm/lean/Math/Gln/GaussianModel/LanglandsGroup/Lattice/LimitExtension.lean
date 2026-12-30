import Gln.GaussianModel.LanglandsGroup.Lattice.Maps
import Gln.GaussianModel.Foundations.Limit.OptimalRepresentatives

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Sheaf Lin.Sub Maass Filter Topology Lattices
open GaussianFoundations.Probe (Separate)

variable {L L' D D' : Lin} [World L] [World L'] [World D] [World D'] {ι α : Type} [Finite ι] [Fintype α] {F₀ F : SubField L} {𝒰 : Ultrafilter ℕ}

theorem StepsIn.exists_to {Y : α → L.Sub ι} {Y' : α → L'.Sub ι} {J : α → L'.Div} (h : StepsIn F₀ F) (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L')
    (m : ∀ k, F₀ (Y k)) (y : ∀ k, Neutral (Y k)) (lim : ∀ k, Λ.To (fun _ => Y k) (Y' k)) (s : Separate J)
    (o : ∀ k, ∀ᶠ n in 𝒰, DivOver F₀ (Λ.term n (J k))) (a : ℝ) : ∃ X, Λ.To X (latStep Y' J a) ∧ ∀ n, F (X n) := by
  refine latStep_mem_of_near (fun k => ((lim k).neutral fun _ => y k).1) s (Λ.closed_cls (fun _ => F.toClass) ι) (fun a η p => ?_) a
  obtain ⟨V, disjoint, v⟩ := s.exists_le
  choose pos le eq using v
  have sep n : Separate fun k => Λ.term n (V k) :=
    ⟨fun k => Λ.div_nonneg_iff.1 (pos k) n, fun _ _ ne => by beta_reduce; rw [← Limit.term_inf, disjoint ne, map_zero, map_zero]⟩
  have degree (V) : Tendsto (fun n => ddeg (Λ.term n V)) 𝒰 (𝓝 (ddeg V)) := by simpa using Λ.tendsto_divisorDegree V
  have near : ∀ᶠ n in 𝒰, ∃ X : {X : L.Sub ι // F X}, Bdl X.1 ∧
      ∀ X', Bdl X' → latDeg Y (Λ.term n <| V ·) X' - a * rk X' ≤ latDeg Y (Λ.term n <| V ·) X - a * rk X.1 + η := by
    obtain ⟨δ, d, small⟩ := exists_pos_mul_lt p (2 + |a|)
    obtain ⟨ε, e, tiny⟩ := exists_pos_mul_lt d (∑ k, Nat.card ι * 2 * (3 + 2 * (ddeg (V k) + 1)))
    filter_upwards [eventually_all.2 o, eventually_all.2 fun k => (degree (V k)).eventually_le_const (lt_add_one _),
      eventually_all.2 fun k => (degree (J k - V k)).eventually_le_const (u := ε) (by rwa [map_sub, eq, sub_self])] with n o bound close
    choose I i k using fun k => (divOver_iff (Λ.div_nonneg_iff.1 (s.nonneg k) n)).1 (o k) ε e
    have k' j : Lattices.Near (Λ.term n (V j)) (2 * ε) (I j) := by
      obtain ⟨r, l, h⟩ := near_unit.1 (k j)
      have := close j; simp only [map_sub] at this
      exact near_unit.2 ⟨by linarith, (len_mono le_rfl (ideal_anti (Λ.div_le_iff.1 (le j) n)) (by simp)).trans (by linarith), by linarith⟩
    have total : ∑ k, Nat.card ι * (2 * ε) * (3 + 2 * ddeg (Λ.term n (V k))) ≤ δ := by
      grw [← tiny, Finset.sum_mul]; refine Finset.sum_le_sum fun k _ => ?_; grw [bound k]; linarith
    obtain ⟨X, f, b, l⟩ := h.exists_near (approx y (sep n) (fun j => (k' j).pow)
      ((Finset.sum_le_sum fun k _ => le_mul_of_one_le_right (by positivity) (by linarith [divisor_degree_nonneg ((sep n).nonneg k)])).trans total) total)
      (Class.finsetInf _ fun k _ => Class.sup _ (images_sheaf (m k)) (Class.pow _ (i k))) a
    exact ⟨⟨X, f⟩, b, fun X' x => by linarith [l X' x]⟩
  obtain ⟨X, near⟩ := near.choice
  obtain ⟨S, t⟩ := Λ.exists_lim (X := fun n => (X n).1) <| .of_ht_le (C := |a| * Nat.card ι + η) <| near.mono fun n ⟨b, l⟩ => ⟨b, by
    have := l ⊥ Bdl.bot; rw [latDeg_bot (sep n).nonneg, rk_bot] at this
    nlinarith [latDeg_le (Y := Y) (sep n).nonneg (X n), neg_le_abs a, abs_nonneg a, rk_nonneg (X n).1, rk_le_card (X n).1]⟩
  have len {X S} (t : Λ.To X S) : Tendsto (fun n => ∑ k, excessLength (Λ.term n (V k)) (X n) (Y k) + a * rk (X n)) 𝒰 (𝓝 (∑ k, excessLength (J k) S (Y' k) + a * rk S)) := by
    refine (tendsto_finsetSum _ fun k _ => ?_).add (t.tendsto_rk.const_mul a)
    rw [← (excessLength_mono (pos k) (le k) S (Y' k)).antisymm (by simpa [eq] using excessLength_sub_le (pos k) (le k) S (Y' k))]
    simpa only [div_one, excessLength] using ((t.prod (lim k)).tendsto_lenAt (V k) (.fst + .snd)).sub ((degree (V k)).mul (lim k).tendsto_rk)
  have key {S'} (b : Bdl S') : Bdl S ∧ ht S ≤ ht S' + (∑ k, excessLength (J k) S' (Y' k) + a * rk S') - (∑ k, excessLength (J k) S (Y' k) + a * rk S) + η := by
    obtain ⟨X', best⟩ := Λ.exists_best b
    refine t.ht_le_of_tendsto (near.mono fun n ⟨b, l⟩ => ⟨b, ?_⟩) (((best.tendsto_ht.add (len best.lim)).sub (len t)).add_const η)
    have := l _ (best.bdl n); simp only [latDeg] at this; linarith
  exact ⟨S, ⟨_, t, fun n => (X n).2⟩, (key Bdl.bot).1, fun S' b => by simp only [latDeg]; linarith [(key b).2]⟩

theorem exists_limit_extension_div_mem {D D' : Lin} [World D] [World D'] {𝒰 : Ultrafilter ℕ} (h : StepsIn F₀ F) (χ : Ext L D) (k : χ.KeepsSlopes)
    (Λ : ModelUltralimit 𝒰 (fun _ => D) (fun _ => 1) D') (δ : Ext D D') (diag : ∀ {ι : Type} [Finite ι] (X : D.Sub ι), Λ.To (fun _ => X) (δ X))
    (ψ : Ext D' L') (k' : ψ.KeepsSlopes) :
    ∃ O : LimitSubfieldData F₀ F (ψ.comp (δ.comp χ)), ∀ V, 0 ≤ V → (∀ᶠ n in 𝒰, DivOver (F₀.image χ.toFieldEmbedding) (Λ.term n V)) → ψ.div V ∈ O.div := by
  obtain ⟨j, lim⟩ : ∃ j : SitedFieldEmbedding D' (FieldUltrapower 𝒰 D), ∀ {ι : Type} [Finite ι] {Y} {X : D'.Sub ι}, Λ.To Y X → j X = ulim 𝒰 Y := by
    choose Y y using fun {ι : Type} [Finite ι] (X : D'.Sub ι) => Λ.exists_to X
    have e {ι : Type} [Finite ι] {Z} {X : D'.Sub ι} (t : Λ.To Z X) : ulim 𝒰 (Y X) = ulim 𝒰 Z := ultralimit_eq_iff.2 ((y X).dist_zero t)
    exact ⟨⟨⟨.mk' (fun X => ulim 𝒰 (Y X)) (fun X Z => by simp [e ((y X).inf (y Z))]) (fun f X => by simp [e ((y X).map f)])
      fun f X => by simp [e ((y X).comap f)], fun X => rk_ultralimit_eq (y X).tendsto_rk⟩, fun g X => (e (Λ.to_perm g (y X))).trans (ultralimit_perm ..)⟩, e⟩
  let u := χ.toFieldEmbedding.upow 𝒰
  let P := (((F.upow 𝒰).image u).preimage j).image ψ.toFieldEmbedding
  let emb : PartialFieldEmb P (FieldUltrapower 𝒰 L) := u.invOn.comp ((ψ.toFieldEmbedding.transfer j).restrict fun _ _ _ ⟨X, _, e⟩ => ⟨X, trivial, e⟩) (by
    rintro _ _ _ ⟨X, ⟨A, -, e⟩, rfl⟩; exact ⟨A, trivial, e.trans (ψ.toFieldEmbedding.transfer_apply j).symm⟩)
  have spec {ι : Type} [Finite ι] {X : D'.Sub ι} {A} (e : u A = j X) : emb (ψ X) = A :=
    show u.invOn (ψ.toFieldEmbedding.transfer j (ψ.toFieldEmbedding X)) = A by rw [SitedFieldEmbedding.transfer_apply, ← e, SitedFieldEmbedding.invOn_apply]
  have old {ι : Type} [Finite ι] {X : ℕ → L.Sub ι} {S} (m : ∀ n, F (X n)) (t : Λ.To (fun n => χ (X n)) S) : P (ψ S) ∧ emb (ψ S) = ulim 𝒰 X :=
    have e : u (ulim 𝒰 X) = j S := (SitedFieldEmbedding.uprod_ultralimit ..).trans (lim t).symm
    ⟨⟨S, ⟨_, SubField.uprod_ultralimit (.of_forall m), e⟩, rfl⟩, spec e⟩
  refine ⟨⟨P, ψ.div '' {V | 0 ≤ V ∧ ∀ᶠ n in 𝒰, DivOver (F₀.image χ.toFieldEmbedding) (Λ.term n V)}, fun {ι α _ _ Y J} m y s d a => ?_, 𝒰, Λ.le_atTop, emb, ?_,
    fun m => old (fun _ => m) (diag _), fun m => ?_⟩, fun V p o => ⟨V, ⟨p, o⟩, rfl⟩⟩
  · choose V v e using d
    obtain rfl := funext e
    replace s : Separate V := ⟨fun k => (v k).1, fun _ _ ne => by simpa only [← ψ.div_inf, ψ.divisorDegree_div] using s.inf ne⟩
    obtain ⟨X, t, x⟩ := (h.ext χ k).exists_to Λ (Y := fun k => χ (Y k)) (fun k => ⟨_, m k, rfl⟩) (by simpa) (fun _ => diag _) s (fun k => (v k).2) a
    choose A f e using x
    obtain rfl := funext e
    exact (congrArg (P ·) (latStep_ext ψ k' (fun k => δ.bdl_iff.2 (χ.bdl_iff.2 (y k).1)) s a)).mpr (old f t).1
  · rintro _ _ _ ⟨_, ⟨X, ⟨A, m, e⟩, rfl⟩, rfl⟩; exact (congrArg (F.upow 𝒰 ·) (spec e)).mpr m
  · obtain ⟨X, -, x, rfl⟩ := SubField.uprod_apply.1 m
    have n i : Neutral (χ (X i)) := χ.neutral_iff.2 (x i).2
    obtain ⟨S, t⟩ := Λ.exists_lim (.of_ht_le (C := 0) (.of_forall fun i => ⟨(n i).1, by rw [(n i).2, zero_div]⟩))
    have := old (fun i => (x i).1) t
    exact ⟨_, this.1, ψ.neutral_iff.2 (t.neutral n), this.2⟩

end LanglandsGroupTheory
