import Gln.GaussianModel.RankTwo.SignComparison.Twist.LocalBound.Defs
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.ColengthBaseInvariance
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Product

noncomputable section
namespace RankTwoForms.Same.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Heights Heights.Complete ValuedField Filter Topology
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {S T : Set Site} {Y Y' J : K.Mod Unit} {B B' : P → K.Mod Unit} {N : K.Sub Unit}
  {A : P → K.Sub Unit} {v : Weight P} {M Z : Samp K P} {Λ Λ' x : ℝ}

theorem len_inf_sub {C : K.Sub Unit} (l : C ≤ N) (J I : K.Mod Unit) (n : On Sᶜ N) (c : On Sᶜ C) (w : J ≲ I := by within) (j : Lies S J := by sites)
    (i : Lies S I := by sites) : len (J ⊓ sub N) (I ⊔ sub C) = exc N C * len J I := by
  have h := len_smul_target_right (A := (⊥ : K.Sub Unit)) (S := S) (by sites) c (lat N) J I (w := by simpa using w)
  have p : C.pow Unit = C := by ext x; simp
  simp only [smul_eq_mul, p, bot_sup_eq, sub.map_bot, sup_bot_eq, span_lat] at h
  rw [← h, mul_comm _ J, mul_comm _ I, mul_lat, mul_lat, ← len_inf, ← len_inf _ (I ⊓ _ ⊔ _), sup_comm (I ⊓ _), ← sup_inf_assoc_of_le _ (sub.mono l),
    sup_comm I]
  congr 1; order

theorem sup_inf_sub (I J : K.Mod Unit) (N : K.Sub Unit) (a : Apart I (sub N) := by sites) (b : Apart J (sub N) := by sites) :
    (I ⊔ J) ⊓ sub N = I ⊓ sub N ⊔ J ⊓ sub N := by rw [← mul_lat, ← mul_lat, ← mul_lat, sup_mul_eq]

structure Layer (S : Set Site) (Y : K.Mod Unit) (B : P → K.Mod Unit) : Prop where
  countable : S.Countable
  lies : Lies S Y
  lies' (z) : Lies S (B z)
  bounded : Y ≲ ball 0
  within : Y ≲ᵤ B

def tensHull (Y : K.Mod Unit) (B : P → K.Mod Unit) (v : Weight P) (M : Samp K P) (Λ : ℝ) : ℝ :=
  sInf {h | ∃ (N A : _) (T : Set Site), T.Countable ∧ (∀ z, A z ≤ N) ∧ sampledSystem₂ N A = M ∧ On T N ∧ (∀ z, On T (A z)) ∧ Lies Tᶜ Y ∧ (∀ z, Lies Tᶜ (B z)) ∧
    h = v.lenHull Λ (Y ⊓ sub N) fun z => B z ⊔ sub (A z)}

namespace Layer
variable (h : Layer S Y B)
include h

theorem eq [HasLim A] (l : ∀ z, A z ≤ N) (n : On Sᶜ N := by sites) (a : ∀ z, On Sᶜ (A z) := by sites) :
    tensHull Y B v (sampledSystem₂ N A) Λ = v.lenHull Λ (Y ⊓ sub N) fun z => B z ⊔ sub (A z) := by
  obtain ⟨T, t, n₁, a₁⟩ := exists_common_sites N A
  replace n := On.inter n₁ n; replace a z := On.inter (a₁ z) (a z)
  have i : S ⊆ (T ∩ Sᶜ)ᶜ := fun _ s h => h.2 s
  replace t := t.mono (Set.inter_subset_left (t := Sᶜ))
  generalize T ∩ Sᶜ = T at n a i t
  refine (congrArg sInf (Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩)).trans (csInf_singleton _)
  · exact ⟨N, A, T, t, l, rfl, n, a, Lies.mono h.lies i, fun z => Lies.mono (h.lies' z) i, rfl⟩
  rintro _ ⟨N', A', T', t', l', e, n', a', y, b, rfl⟩
  have := HasLim.of_on t' a'
  obtain ⟨g, eN, eA⟩ := sample_eq_iff.1 e.symm
  simp only [inf_of_le_right (l _), inf_of_le_right (l' _)] at eA
  obtain ⟨u, p, q⟩ := Site.exists_glue₂ (S := S ∩ T'ᶜ) (T := T ∩ g ⁻¹' T') (h.countable.mono Set.inter_subset_left) (t.mono Set.inter_subset_left) 1 g
    (Set.disjoint_left.2 fun _ a b => i a.1 b.1)
    ((disjoint_compl_left (a := T')).mono (Set.image_subset_iff.2 Set.inter_subset_right) (Set.image_subset_iff.2 Set.inter_subset_right))
  have q {C D : K.Sub Unit} (c : On T C) (d : On T' D) (e : perm g C = D) : perm u C = D := by
    subst e; rw [on_perm] at d; exact On.congr (On.inter c d) q
  rw [← v.lenHull_move u Λ (Y ⊓ sub N)]
  simp only [Hom.map_inf, Hom.map_sup, move_sub, q n n' eN, fun z => q (a z) (a' z) (eA z), Lies.fixed (Lies.inter h.lies y) p,
    fun z => Lies.fixed (Lies.inter (h.lies' z) (b z)) p]

protected theorem mul (t : T.Countable) (n : On T N) (a : ∀ z, On T (A z)) : Layer (S ∪ T) (Y ⊓ sub N) fun z => B z ⊔ sub (A z) := by
  obtain ⟨c, y, b, _, _⟩ := h
  exact ⟨c.union t, by sites, fun z => by have := b z; have := a z; sites, by within, by within_all⟩

protected theorem move (g : Equiv.Perm Site) : Layer (g '' S) (move g Y) fun z => move g (B z) :=
  ⟨h.1.image g, Lies.image h.2 g, fun z => Lies.image (h.3 z) g, by simpa using h.4.move g, h.5.move g⟩

theorem exists_copy (M : Samp K P) : ∃ (N A : _) (T : Set Site), T.Countable ∧ Disjoint S T ∧ On T N ∧ (∀ z, On T (A z)) ∧ (∀ z, A z ≤ N) ∧ sampledSystem₂ N A = M ∧
    ∀ {Y B}, Layer S Y B → ∀ v Λ, tensHull Y B v M Λ = v.lenHull Λ (Y ⊓ sub N) fun z => B z ⊔ sub (A z) := by
  obtain ⟨N, A, T, t, d, n, a, l, rfl⟩ := M.exists_off h.countable
  have := HasLim.of_on t a
  exact ⟨N, A, T, t, d, n, a, l, rfl, fun k _ _ => k.eq l (On.compl n d) fun z => On.compl (a z) d⟩

theorem hull_mul (t : T.Countable) (d : Disjoint S T) (n : On T N) (a : ∀ z, On T (A z)) (l : ∀ z, A z ≤ N) :
    tensHull Y B v (M * sampledSystem₂ N A) Λ = tensHull (Y ⊓ sub N) (fun z => B z ⊔ sub (A z)) v M Λ := by
  obtain ⟨N', A', T', t', d', n', a', l', rfl, e⟩ := (h.mul t n a).exists_copy M
  have := HasLim.of_on t a; have := HasLim.of_on t' a'
  have ⟨d₁, d₂⟩ := Set.disjoint_union_left.1 d'
  have s : sampledSystem₂ (N ⊓ N') (fun z => A z ⊔ A' z) = sampledSystem₂ (N ⊓ N') fun z => N ⊓ N' ⊓ (A z ⊔ A' z) := sample_eq_iff.2 ⟨1, by simp, fun _ => by rw [perm_one, inf_left_idem]⟩
  rw [e (h.mul t n a), mul_comm, sampled_mul_of_disjoint d₂ n a n' a', s, h.eq (fun z => inf_le_left) (by sites)
    fun z => by have := a z; have := a' z; sites, Hom.map_inf, ← inf_assoc]
  refine v.lenHull_congr fun z => ?_
  have := a z; have := a' z; have := h.lies' z
  have l := sub.mono (l z); have l' := sub.mono (l' z)
  have p := sup_inf_assoc_of_le (B z ⊔ sub (A z)) l'
  have q := sup_inf_assoc_of_le (B z ⊓ sub N' ⊔ sub (A' z)) (inf_le_of_left_le (b := sub N') l)
  rw [sup_inf_sub (B z) (sub (A z)) N'] at p; rw [sup_inf_sub (B z ⊓ sub N') (sub (A' z)) N] at q
  simp only [Hom.map_inf, Hom.map_sup]
  refine le_antisymm (by order) (le_inf inf_le_left (le_trans (le_of_le_of_eq ?_ q) (by order)))
  exact le_inf (le_trans (le_of_le_of_eq (by order) p) (by order)) (by order)

theorem hull_move (g) : tensHull (move g Y) (fun z => move g (B z)) v M Λ = tensHull Y B v M Λ := by
  obtain ⟨N, A, T, t, d, n, a, l, rfl, e⟩ := h.exists_copy M
  have := HasLim.of_on t a
  have := HasLim.of_on (t.image g) fun z => On.image (a z) g
  have d := (Set.disjoint_image_iff g.injective).2 d
  have s : sampledSystem₂ N A = sampledSystem₂ (perm g N) fun z => perm g (A z) := sample_eq_iff.2 ⟨g, rfl, fun _ => Hom.map_inf ..⟩
  rw [e h, s, (h.move g).eq (fun z => (perm g).mono (l z)) (On.compl (On.image n g) d) fun z => On.compl (On.image (a z) g) d, ← v.lenHull_move g Λ (Y ⊓ _)]
  simp only [Hom.map_inf, Hom.map_sup, move_sub]

theorem hull_one : tensHull Y B v 1 Λ = v.lenHull Λ Y B := by rw [Samp.one_def, h.eq (by simp)]; simp

theorem hull_nonneg (v M) (Λ : ℝ) (p : 0 ≤ Λ := by positivity) : 0 ≤ tensHull Y B v M Λ := by
  obtain ⟨N, A, T, t, d, n, a, l, rfl, e⟩ := h.exists_copy M
  rw [e h]; exact v.lenHull_nonneg _ _ (h.mul t n a).within

theorem hull_mono (v M) (o : Λ ≤ Λ') (p : 0 ≤ Λ := by positivity) : tensHull Y B v M Λ ≤ tensHull Y B v M Λ' := by
  obtain ⟨N, A, T, t, d, n, a, l, rfl, e⟩ := h.exists_copy M
  rw [e h, e h]; exact v.lenHull_mono o le_rfl (fun _ => le_rfl) (h.mul t n a).within

theorem mul_hull_le (r : ∀ z, M.rank z = x) (v Z) (Λ : ℝ) (p : 0 ≤ Λ := by positivity) (q : 0 ≤ x := by positivity) :
    x * tensHull Y B v Z Λ ≤ tensHull Y B v (M * Z) Λ := by
  obtain ⟨N, A, T, t, d, n, a, l, rfl, e⟩ := h.exists_copy Z
  rw [e h, h.hull_mul t d n a l]
  replace h := h.mul t n a
  generalize Y ⊓ sub N = Y, (fun z => B z ⊔ sub (A z)) = B, S ∪ T = S at h
  obtain ⟨N, A, T, t, d, n, a, l, rfl, e⟩ := h.exists_copy M
  rw [e h]
  have := HasLim.of_on t a
  obtain ⟨c, y, b, _, w⟩ := h
  have := v.mul_lenHull_le_of_lenShare (Z := lat N) (B := B) (C := fun z => B z ⊔ sub (A z)) (M := Y) (y := x) (ε := 0) c Λ (fun z => ?_) (fun J j o => ?_) (b := b)
  · rwa [smul_eq_mul, mul_comm _ Y, mul_lat, mul_zero, add_zero] at this
  · have := b z; rw [smul_eq_mul, lat_mul]; order
  · rw [smul_eq_mul, mul_comm _ J, mul_lat, add_zero, Weight.lenShare, ← v.const_mul]
    refine (congrArg v (funext fun z => ?_)).le
    rw [len_inf_sub (l z) J (B z) (On.compl n d) (On.compl (a z) d) (by have := w.within z; within) o (b z), ← r z, Samp.rank_sampledSystem]

end Layer

variable {X V : Space K P} {e : P → ℝ}

theorem exists_layer (x : X.Valid) (y : Y ≤ X.lat) (e : P → ℝ) (b : Bdd e := by fun_prop) : ∃ S, X.sites ⊆ S ∧ Layer S Y (X.vanish e) := by
  obtain ⟨S, c, l⟩ := exists_lies Y
  have := x.source_on
  exact ⟨X.sites ∪ S, by simp, x.countable.union c, by sites, fun z => by have := x.kernel_on z; rw [Space.vanish, vanish]; sites, by within, by within_all⟩

theorem Layer.off (h : Layer S Y (X.vanish e)) (x : X.Valid) (d : Disjoint X.sites T) (y : Lies Tᶜ Y) : Layer (S ∩ Tᶜ) Y (X.vanish e) :=
  ⟨h.1.mono Set.inter_subset_left, Lies.inter h.2 y, fun z => Lies.inter (h.3 z) <| by
    have := x.source_on; have := x.kernel_on z; rw [Space.vanish, vanish]; sites, h.4, h.5⟩

theorem tensHull_samp_eq_lenHull [HasLim A] (x : X.Valid) (y : Y ≤ X.lat) (b : Bdd e) (n : On T N) (a : ∀ z, On T (A z)) (d : Disjoint X.sites T) (o : Lies Tᶜ Y) :
    tensHull Y (X.vanish e) v (sampledSystem₂ N A) Λ = v.lenHull Λ (Y * lat N) (vanish (X.lat * lat N) (fun z => X.kernel z ⊔ A z) e) := by
  obtain ⟨S, -, h⟩ := exists_layer x y e
  have := x.source_on
  have s : sampledSystem₂ N A = sampledSystem₂ N fun z => N ⊓ A z := sample_eq_iff.2 ⟨1, by simp, by simp⟩
  rw [s, (h.off x d o).eq (fun _ => inf_le_left) (by sites) fun z => by have := a z; sites, mul_lat (I := Y), mul_lat (I := X.lat)]
  refine v.lenHull_congr fun z => ?_
  have := a z; have := x.kernel_on z
  have k : N ⊓ (X.kernel z ⊔ N ⊓ A z) = N ⊓ (X.kernel z ⊔ A z) := by
    simpa using inf_inf_sup (S := X.sites) (N := ⊤) (N' := N) (A := X.kernel z) (A' := A z) (by sites) (by sites) (by sites) (by sites)
  rw [← inf_vanish (A := fun z => X.kernel z ⊔ A z) inf_le_right inf_le_right, inf_assoc, inf_assoc]
  congr 1
  rw [inf_comm, sup_comm, sup_inf_assoc_of_le _ inf_le_left] at k
  rw [vanish_apply (X.lat ⊓ _), ← k, inf_comm, sup_comm, sup_inf_assoc_of_le _ (sub.mono inf_le_left), Space.vanish, vanish,
    sup_inf_sub (twist (e z) X.lat) (sub (X.kernel z)) N]
  simp only [Hom.map_inf, Hom.map_sup, twist_sub]
  order

theorem mulHull_eq_tensHull (x : X.Valid) (y : Y ≤ X.lat) (b : Bdd e := by fun_prop) : mulHull X Y v e M Λ = tensHull Y (X.vanish e) v M Λ := by
  obtain ⟨S, i, h⟩ := exists_layer x y e
  refine (congrArg sInf (Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩)).trans (csInf_singleton _)
  · obtain ⟨N, A, T, t, d, n, a, -, rfl⟩ := M.exists_off h.countable
    have := HasLim.of_on t a
    have o := Lies.compl h.lies d.symm
    exact ⟨N, A, this, T, rfl, n, a, d.mono_left i, o, tensHull_samp_eq_lenHull x y b n a (d.mono_left i) o⟩
  · rintro _ ⟨N, A, _, T, rfl, n, a, d, o, rfl⟩; exact (tensHull_samp_eq_lenHull x y b n a d o).symm

theorem mulHull_samp_eq [HasLim A] (x : X.Valid) (y : Y ≤ X.lat) (n : On T N) (a : ∀ z, On T (A z)) (d : Disjoint X.sites T) (o : Lies Tᶜ Y := by sites)
    (b : Bdd e := by fun_prop) : mulHull X Y v e (sampledSystem₂ N A) Λ = v.lenHull Λ (Y * lat N) (vanish (X.lat * lat N) (fun z => X.kernel z ⊔ A z) e) := by
  rw [mulHull_eq_tensHull x y, tensHull_samp_eq_lenHull x y b n a d o]

theorem mulHull_space (x : X.Valid) (y : Y ≤ X.lat) (n : V.Valid) (d : Disjoint X.sites V.sites) (o : Lies V.sitesᶜ Y := by sites) (b : Bdd e := by fun_prop) :
    mulHull X Y v e V.toSample₂ Λ = v.lenHull Λ (Y * V.lat) ((X * V).vanish e) := by
  have := n.hasLim; have := x.source_on; have := n.source_on
  rw [Space.toSample₂, mulHull_samp_eq x y n.source_on n.kernel_on d o, lat_mul_lat (Q := X.source)]; rfl

theorem exists_move_off (x : X.Valid) (y : Y ≤ X.lat) (c : T.Countable) (d : Disjoint X.sites T) : ∃ Y' ≤ X.lat, Lies Tᶜ Y' ∧
    (∀ v e, X.share v e Y' = X.share v e Y) ∧ ∀ e, Bdd e → ∀ v M Λ, mulHull X Y' v e M Λ = mulHull X Y v e M Λ := by
  obtain ⟨U, u, k, l⟩ := exists_lies_union X.sites Y
  obtain ⟨g₀, dg⟩ := Site.exists_disjoint u (x.countable.union c)
  obtain ⟨g, p, q⟩ := Site.exists_glue₂ x.countable u 1 g₀ k (by simpa using (Set.disjoint_union_left.1 dg).1)
  have f : move g X.lat = X.lat := Lies.fixed (lies_lat.2 x.source_on) p
  have f' (e z) : move g (X.vanish e z) = X.vanish e z := Lies.fixed (Lies.vanish (lies_lat.2 x.source_on) (x.kernel_on z)) p
  have y' : move g Y ≤ X.lat := f ▸ (move g).mono y
  refine ⟨move g Y, y', Lies.mono (Lies.copy l p) ?_, fun v e => ?_, fun e b v M Λ => ?_⟩
  · rw [Set.image_congr q]; exact Set.union_subset d.subset_compl_right (Set.disjoint_union_left.1 dg).2.subset_compl_left
  · rw [Space.share, Space.share, ← v.lenShare_move g _ Y]; simp only [f']
  · obtain ⟨S, -, h⟩ := exists_layer x y e
    rw [mulHull_eq_tensHull x y, mulHull_eq_tensHull x y', ← h.hull_move g]; simp only [f']

theorem mulHull_one (x : X.Valid) (y : Y ≤ X.lat) (b : Bdd e := by fun_prop) : mulHull X Y v e 1 Λ = v.lenHull Λ Y (X.vanish e) := by
  obtain ⟨S, -, h⟩ := exists_layer x y e
  rw [mulHull_eq_tensHull x y, h.hull_one]

variable {y : Frame K P × Frame K P}

theorem pairHull_mono (a : y.1.Valid) (b : y.2.Valid) (l : Y ≤ y.1.lat) (v M) (o : Λ ≤ Λ') (p : 0 ≤ Λ := by positivity) (q : 0 ≤ x := by positivity)
    (d : Bdd e := by fun_prop) : pairHull y Y v e M x Λ ≤ pairHull y Y v e M x Λ' := by
  obtain ⟨S, -, h⟩ := exists_layer a.toValid l e
  have := a.rank_pos; have := b.rank_pos; have := b.κ_pos
  simp only [pairHull, mulHull_eq_tensHull a.toValid l d]
  gcongr; exact h.hull_mono _ _ (by gcongr)

theorem pairHull_nonneg (a : y.1.Valid) (b : y.2.Valid) (l : Y ≤ y.1.lat) (v M) (p : 0 ≤ Λ := by positivity) (q : 0 ≤ x := by positivity)
    (d : Bdd e := by fun_prop) : 0 ≤ pairHull y Y v e M x Λ := by
  obtain ⟨S, -, h⟩ := exists_layer a.toValid l e
  have := a.rank_pos; have := b.rank_pos; have := b.κ_pos
  rw [pairHull, mulHull_eq_tensHull a.toValid l d]
  exact div_nonneg (h.hull_nonneg _ _ _) (by positivity)

theorem pairHull_one_le (a : y.1.Valid) (b : y.2.Valid) (l : Y ≤ y.1.lat) (r : ∀ z, M.rank z = x) (p : 0 ≤ Λ := by positivity) (q : 0 < x := by positivity)
    (d : Bdd e := by fun_prop) : pairHull y Y v e 1 1 Λ ≤ pairHull y Y v e M x Λ := by
  obtain ⟨S, -, h⟩ := exists_layer a.toValid l e
  have := a.rank_pos; have := b.rank_pos; have := b.κ_pos
  simp only [pairHull, mulHull_eq_tensHull a.toValid l d, one_mul]
  grw [← h.mul_hull_le r v y.2.toSample₂ (Λ * y.2.κ)]
  exact le_of_eq (by field_simp)

theorem le_pairHull_of_keeps {t ε : ℝ} (h : y.2.Keeps y.1 v e t ε) (a : y.1.Valid) (b : y.2.Valid) (d : Disjoint y.1.sites y.2.sites) (l : Y ≤ y.1.lat)
    (o : t * Λ ≤ (1 - t) * Λ') (p : 0 ≤ Λ := by positivity) (p' : 0 ≤ Λ' := by positivity) (q : 0 ≤ t := by positivity) (bd : Bdd e := by fun_prop) :
    t * (v.lenHull (Λ * y.1.κ) Y (y.1.vanish e) / (y.1.κ * y.1.rank)) ≤ pairHull y Y v e 1 1 Λ' + Λ' * ε := by
  obtain ⟨X, T⟩ := y
  dsimp only at *
  obtain ⟨Y', l', off, -, eq⟩ := exists_move_off a.toValid l b.countable d
  rw [pairHull, ← mulHull_one a.toValid l, ← eq e bd, ← eq e bd, mulHull_one a.toValid l', one_mul, one_mul, mulHull_space a.toValid l' b.toValid d]
  have := a.rank_pos; have := b.rank_pos; have := b.κ_pos; have := a.κ_pos; have := a.source_on; have := b.source_on
  rw [← sub_le_iff_le_add, le_div_iff₀ (by dsimp only; positivity)]
  refine v.le_lenHull fun J' j w => ?_
  obtain ⟨H, hH⟩ := id bd
  have e' : (X.toSpace * T.toSpace).lat = X.lat * T.lat := Frame.lat_smul a.toValid b d
  have i : Y' * T.lat ≤ X.lat * T.lat := mul_le_mul_of_apart l' le_rfl
  obtain ⟨J, j₁, j₂, j₃, s, c⟩ := h d Y' l' off (J' ⊔ twist |H| (X.lat * T.lat)) (sup_le (j.trans i) (twist_le _ (abs_nonneg _))) ⟨_, le_sup_right⟩
  have u := v.lenHull_le (Λ * X.κ) (X.vanish e) j₁
  have σ := v.lenShare_nonneg (X.vanish e) J
  have n := (b.smul a.toValid d).len_nonneg (J * T.lat) (J' ⊔ twist |H| (X.lat * T.lat))
  have m := (b.smul a.toValid d).len_mono (le_refl (Y' * T.lat)) (le_sup_left (a := J') (b := twist |H| (X.lat * T.lat)))
  replace c : t * X.len Y' J ≤ (X.toSpace • T).len (Y' * T.lat) J' := by linarith
  rw [Space.share, Space.share, v.lenShare_sup_of_le fun z => e' ▸ twist_le_vanish ((le_of_abs_le (hH z)).trans (le_abs_self _))] at s
  simp only [Frame.len, toSpace_smul, κ_smul, Space.mul_rank] at s c
  dsimp only
  grw [u]
  rw [← le_div_iff₀ (by positivity)]
  have o := mul_le_mul_of_nonneg_right o (div_nonneg σ a.rank_pos.le)
  refine le_of_le_of_eq (b := len (Y' * T.lat) J' / (T.κ * (X.rank * T.rank)) + Λ' * (v.lenShare ((X.toSpace * T.toSpace).vanish e) J' / (X.rank * T.rank))) ?_ (by field_simp)
  have : (len Y' J + Λ * X.κ * v.lenShare (X.vanish e) J) / (X.κ * X.rank) = len Y' J / (X.κ * X.rank) + Λ * (v.lenShare (X.vanish e) J / X.rank) := by field_simp
  rw [this]; linear_combination c + Λ' * s + o

end RankTwoForms.Same.Twist
