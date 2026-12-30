import Gln.GaussianModel.RankTwo.Multipliers.Jets.Taylor.Basic
import Gln.GaussianModel.RankTwo.Multipliers.Jets.Taylor.BinomialAtPoint
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Divisor.Hamming

namespace RankTwoForms.Binomial
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset SubsystemClass

section
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {S T : Set Site} {g : ℕ → Perm Site} {C A : Ω.Sub Unit}

theorem emb_atLeast {F : SubField Ω} (σ : PartialFieldEmb F Ω') {β : Type} {X : β → Ω.Sub Unit} (x : ∀ i, F (X i)) (I r) : σ (atLeast I X r) = atLeast I (σ <| X ·) r := by
  unfold atLeast
  rw [σ.map_finsetSup fun _ _ => Class.finsetInf _ fun i _ => x i]
  exact sup_congr rfl fun _ _ => σ.map_finsetInf fun i _ => x i

theorem hamming_top (p : Copies S T g) (c : On T C) (a : On T A) (m r) :
    (subsystemClassMk C ⊤ A).hamming m r = subsystemClassMk (atLeast (range m) (fun i => perm (g i) C) r) ⊤ ((range m).sup fun i => perm (g i) A) := by
  simp [SubsystemClass.hamming_eq p c (Class.top _) a]

theorem sys_copies (p : Copies S T g) (a : On T A) (m) : sys ⊤ ((range m).sup fun i => perm (g i) A) = sys ⊤ A ^ m := by
  simpa using (congrArg whole (hamming_top p a a m 0)).symm

theorem hoeffding_exc_atLeast_le {θ γ : ℝ} {m s : ℕ} (p : Copies S T g) (c : On T C) (a : On T A) (pos : 0 < exc ⊤ A) (h : exc C A ≤ θ * exc ⊤ A) (z : 0 ≤ γ) (l : (θ + γ) * m ≤ s) :
    exc (atLeast (range m) (fun i => perm (g i) C) s) ((range m).sup fun i => perm (g i) A) ≤ Real.exp (-2 * γ ^ 2 * m) * exc ⊤ A ^ m := by
  have o : (subsystemClassMk C ⊤ A).Over ⊤ ⊤ := by simpa using pos
  have := (o.share_hamming m s).trans_le (binTail_hoeffding (share_nonneg _) o.share_le_one z (le_trans (by gcongr; rwa [share_subsys, div_le_iff₀ pos]) l))
  rwa [share, whole_hamming, hamming_top p c a, sub_subsystemClassMk, whole_subsystemClassMk, Sys.rank_pow, Sys.rank_sys, Sys.rank_sys, div_le_iff₀ (by positivity)] at this

theorem ceil_add_le {a b c : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) (l : a + b ≤ c) (m : ℕ) : ⌈a * m⌉₊ + ⌈b * m⌉₊ ≤ ⌈c * m⌉₊ + 1 := by
  refine Nat.le_of_lt_add_one ((Nat.cast_lt (α := ℝ)).1 ?_)
  push_cast
  linarith [Nat.ceil_lt_add_one (mul_nonneg p m.cast_nonneg), Nat.ceil_lt_add_one (mul_nonneg q m.cast_nonneg), Nat.le_ceil (c * m), mul_le_mul_of_nonneg_right l m.cast_nonneg]

end

variable {K L : Ground} {T : ℕ → Set Site} {S V : Set Site} {I : Finset ℕ} {Y C H : ℕ → (Fun K.k).Sub Unit} {N A R : (Fun K.k).Sub Unit} {Λ : ℝ} {m q r s : ℕ}

theorem _root_.RankTwoForms.IsTaylor.factors {E X} (h : IsTaylor E X m H N A) (e : E.Over K.S.V.const K.S.V.field) (x : X.Over K.S.V.const K.S.V.field)
    (i : IsMinimiser K.S.V.const Λ N A R) : ∃ (g : ℕ → Perm Site) (S T V : Set Site) (Y D : _), Copies S T g ∧ T.Countable ∧ On T Y ∧ sys ⊤ Y = E ∧
      A = (range m).sup (fun i => perm (g i) Y) ⊔ D ∧ H = (fun r => atLeast (range m) (fun i => perm (g i) Y) r ⊓ N) ∧ On V R ∧
      Factors (g · '' T) S V (range m) (fun i => perm (g i) Y) N D R Λ := by
  obtain ⟨g, S, T, Y, D, c, s, t, y, n, d, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨U, u, r⟩ := exists_on R
  obtain ⟨V, v, o⟩ := exists_on_family fun i => perm (g i) Y
  exact ⟨g, S, T, S ∪ (U ∪ V), Y, D, c, t, y, rfl, rfl, rfl, On.inr (On.inl r), fun _ => t.image _, s.union (u.union v), c.pairwise, c.shared, Set.subset_union_left,
    fun _ => ⟨by simpa using e.kernel, On.image y _⟩, fun i => On.inr (On.inr (o i)), n, d, by simpa using x.kernel, i⟩

theorem _root_.RankTwoForms.IsTaylor.extend {X} {Y D : (Fun K.k).Sub Unit} {U : Set Site} (h : IsTaylor (sys ⊤ Y) X m H N A) (e : (sys ⊤ Y).Over K.S.V.const K.S.V.field)
    (x : X.Over K.S.V.const K.S.V.field) (i : IsMinimiser K.S.V.const Λ N A R) (u : U.Countable) (ind : Indep Y D) (od : On U D) :
    ∃ (g : ℕ → Perm Site) (S T V : Set Site) (B : _), Copies ∅ T g ∧ U ⊆ T ∧ On T Y ∧ A = (range m).sup (fun i => perm (g i) Y) ⊔ B ∧
      H = (fun r => atLeast (range m) (fun i => perm (g i) Y) r ⊓ N) ∧ On V R ∧ (∀ i, On Vᶜ (perm (g i) D)) ∧ Factors (g · '' T) S V (range m) (fun i => perm (g i) Y) N B R Λ := by
  obtain ⟨g, S, T, V, Y', B, c, t, y, eq, rfl, rfl, r, f⟩ := h.factors e x i
  obtain ⟨p, -, rfl⟩ := sys_eq_iff.1 eq.symm
  obtain ⟨W, W', w, -, d, wy, wd⟩ := ind.exists_countable
  have sub (i) : (g i * p) '' (p ⁻¹' T ∩ W) ⊆ g i '' T := by rintro _ ⟨s, m, rfl⟩; exact ⟨_, m.1, rfl⟩
  have t : (p ⁻¹' T ∩ W).Countable := w.mono Set.inter_subset_right
  obtain ⟨g', c', same, new⟩ := extend_copies (S := ∅) (g := (g · * p)) ⟨by simp, by simp, fun i j n => (c.pairwise n).mono (sub i) (sub j)⟩ t u f.countable'
  have oy := On.inter (on_perm.1 y) wy
  simp only [← perm_mul, ← fun i => On.congr oy (same i)] at f ⊢
  refine ⟨g', S, _, V, B, c', Set.subset_union_right, On.inl oy, rfl, rfl, r, fun i => On.compl (On.image (On.mono (On.inter od wd) (by grind)) _) (new i),
    fun _ => (t.union u).image _, f.countable', c'.pairwise, fun i => ?_, f.subset, fun i => ⟨(f.factor i).1, On.image (On.inl oy) _⟩, f.on_factor, f.on_source, f.on_kernel,
    f.kernel, f.isMinimiser⟩
  rw [← Set.union_sdiff_self, Set.image_union, Set.image_congr (same i)]
  exact Set.disjoint_union_right.2 ⟨(c.shared i).mono_right (sub i), (new i).mono_left f.subset⟩

namespace Factors
variable (h : Factors T S V I Y N A R Λ)
include h

theorem map (f : K.Hom L) : Factors T S V I (Fun.map f.emb <| Y ·) (Fun.map f.emb N) (Fun.map f.emb A) (Fun.map f.emb R) Λ :=
  ⟨h.countable, h.countable', h.pairwise, h.apart, h.subset, fun i => ⟨field_map f (h.factor i).1, SitedFieldEmbedding.on _ (h.factor i).2⟩, fun i => SitedFieldEmbedding.on _ (h.on_factor i),
    SitedFieldEmbedding.on _ h.on_source, SitedFieldEmbedding.on _ h.on_kernel, field_map f h.kernel,
    by simpa using isMinimiser_map f h.isMinimiser (Class.sup _ (Class.finsetSup _ fun i _ => (h.factor i).1) h.kernel)⟩

theorem off (i) : On Sᶜ (Y i) := On.compl (h.factor i).2 (h.apart i)

theorem rank : exc N (I.sup Y ⊔ A) = exc ⊤ (I.sup Y) * exc N A := by
  rw [mul_comm, ← excess_inf_sup_of_on_compl₂ h.on_source h.on_kernel (Class.top _) (Class.finsetSup _ fun i _ => h.off i), inf_top_eq, sup_comm]

theorem excess_le_centre (z : Centre K L) {U B : L.k.Sub Unit} (u : On Sᶜ U) (b : On Vᶜ B) :
    exc (U ⊓ z.value N) (B ⊔ z.value R) ≤ Λ * (exc (Fun.const _ U) (Fun.const _ B ⊔ I.sup (Fun.map z.emb <| Y ·)) * exc N A) := by
  have k := h.map z.toHom
  have := price_excess_sup_minimiser_le (B := Fun.const _ B) (Z := Fun.map z.emb N ⊓ Fun.const _ U) L.S.V.rich k.isMinimiser h.countable' (On.mono k.on_source h.subset)
    (Class.sup _ (Class.finsetSup _ fun i _ => k.on_factor i) (On.mono k.on_kernel h.subset)) (const_mem L _) (SitedFieldEmbedding.on _ b) (Class.inf _ k.isMinimiser.source (const_mem L _)) inf_le_left
  rw [← sup_assoc, sup_comm _ (Fun.map z.emb A), excess_inf_sup_of_on_compl₂ k.on_source k.on_kernel (SitedFieldEmbedding.on _ u)
    (Class.sup _ (SitedFieldEmbedding.on _ (On.mono b (Set.compl_subset_compl.2 h.subset))) (Class.finsetSup _ fun i _ => k.off i)), Emb.excess_hom_eq, mul_comm (exc N A), inf_comm] at this
  rwa [← (Fun.const L.k).excess_hom_eq, Hom.map_inf, Hom.map_sup, z.const_value h.isMinimiser.source, z.const_value h.isMinimiser.mem]

theorem triangle {M : Lin} [Tensor M] [Complete M] [IsRich M] (z : Centre K L) (ψ : Spot L.S.V.const L.S.V.field M) (o : ∀ i, Disjoint ψ.sites (T i)) (v : Disjoint ψ.sites V)
    (l : r + s ≤ q + 1) (p : 0 < exc ⊤ (I.sup Y)) :
    letI F (r) := atLeast I (ψ <| Fun.map z.emb <| Y ·) r ⊓ ψ.base (Fun.map z.emb N) ⊔ ψ.base (Fun.map z.emb R)
    letI Z (r) := ψ.base (Fun.const _ (z.value (atLeast I Y r ⊓ N ⊔ R)))
    letI ε := ψ.share (subsystemClassMk (Fun.const _ (z.value (atLeast I Y s))) ⊤ (Fun.map z.emb (I.sup Y))) * (Λ * exc N (I.sup Y ⊔ A))
    exc (Z q) (F r) ≤ ε ∧ exc (F q) (Z r) ≤ ε := by
  have k := h.map z.toHom
  have y (i) := (h.factor i).1
  have c (i) : L.S.V.field (Fun.const _ (z.value (Y i))) ∧ On (T i) (Fun.const _ (z.value (Y i))) := ⟨L.S.V.le (const_mem L _), SitedFieldEmbedding.on _ (z.value.on (y i) (h.factor i).2)⟩
  have words (r) : ψ.base (Fun.const _ (z.value (atLeast I Y r))) = atLeast I (ψ <| Fun.const _ <| z.value <| Y ·) r := by
    rw [emb_atLeast _ y, Hom.map_atLeast, emb_atLeast _ fun _ => const_mem L _]
    exact atLeast_congr (fun i _ => (ψ.const (const_mem L _) (On.compl (c i).2 (o i))).symm) _
  have eq (r) : ψ.base (Fun.const _ (z.value (atLeast I Y r ⊓ N ⊔ R))) =
      atLeast I (ψ <| Fun.const _ <| z.value <| Y ·) r ⊓ ψ.base (Fun.map z.emb N) ⊔ ψ.base (Fun.map z.emb R) := by
    have a : K.S.V.field (atLeast I Y r) := Class.atLeast _ fun i _ => y i
    have n := K.S.V.le h.isMinimiser.source
    rw [z.value.map_sup (Class.inf _ a n) (K.S.V.le h.isMinimiser.mem), z.value.map_inf a n, Hom.map_sup, ψ.base.map_sup (const_mem L _) (const_mem L _), Hom.map_inf,
      ψ.base.map_inf (const_mem L _) (const_mem L _), words, z.const_value h.isMinimiser.source, z.const_value h.isMinimiser.mem]
  have top : exc ⊤ (Fun.map z.emb (I.sup Y)) = exc ⊤ (I.sup Y) := by rw [← (Fun.map z.emb).excess_hom_eq]; simp
  have share := ψ.share_subsys (C := Fun.const _ (z.value (atLeast I Y s))) (N := ⊤) (A := Fun.map z.emb (I.sup Y))
    (over_subsystemClassMk.2 ⟨const_mem L _, le_top, Class.top _, field_map _ (Class.finsetSup _ fun i _ => y i), top ▸ p⟩)
    (SitedFieldEmbedding.on _ (z.value.on (Class.atLeast _ fun i _ => y i) (Class.atLeast _ fun i _ => On.compl (h.factor i).2 (o i)))) (Class.top _)
    (SitedFieldEmbedding.on _ (Class.finsetSup _ fun i _ => On.compl (h.factor i).2 (o i)))
  rw [words, top_inf_eq, top,
    Hom.map_finsetSup, (value_inf_sup ψ h.pairwise o k.factor I).2] at share
  beta_reduce
  rw [eq, eq, h.rank, Hom.map_finsetSup, share, show ∀ a, a / exc ⊤ (I.sup Y) * (Λ * (exc ⊤ (I.sup Y) * exc N A)) = Λ * (a * exc N A) from fun _ => by field_simp]
  have zero := ψ.const (X := (⊥ : (Fun L.k).Sub Unit)) (Class.bot _) (Class.bot _)
  have rank (i) : rk (Fun.const _ (z.value (Y i))) = rk (Y i) := by simp [y]
  constructor <;> refine (excess_sup_le₂ ..).trans ?_ <;> rw [excess_eq_zero₂.2 le_sup_right, add_zero]
  · simpa [zero] using k.exc_base_sup_le_mul_exc (D := ⊥) ψ o v c k.factor (by simp) (by simp) (by simp) l (.inl le_rfl)
  · simpa [zero] using k.exc_base_sup_le_mul_exc (D := ⊥) ψ o v k.factor c (by simp) (by simp) (by simp [y]) l (.inr ⟨by simp [y], le_rfl⟩)

end Factors

theorem atLeast_perm_eq_hamming {O : Origin K} {B : Ball} {T : Set Site} {g : ℕ → Perm Site} {Y} (z : Centre K L) (c : Copies S T g) (y : On T Y) (e : sys ⊤ Y = O.prod B.members) (m : ℕ) :
    subsystemClassMk (Fun.const _ (z.value (atLeast (range m) (fun i => perm (g i) Y) ⌈B.radius * m⌉₊))) ⊤ (Fun.map z.emb ((range m).sup fun i => perm (g i) Y)) = O.ham z B m := by
  have f : K.S.V.field Y := (Sys.over_sys.1 (e ▸ Taylor.over_prod O _)).2.1
  rw [Origin.ham, ← e, z.vanishing_sys (Class.top _) f, emb_atLeast _ (by simpa)]
  simpa [z.value.map_perm _ f] using (hamming_top c ((Fun.const _).on (z.value.on f y)) ((Fun.map z.emb).on y) m _).symm

end RankTwoForms.Binomial
