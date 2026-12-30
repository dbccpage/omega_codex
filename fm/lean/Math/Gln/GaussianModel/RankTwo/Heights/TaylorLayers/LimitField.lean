import Gln.GaussianModel.RankTwo.Heights.TaylorLayers.IsomorphicPresentations
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Ultrapower
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Representatives

noncomputable section
namespace RankTwoForms.Heights.Thick
open GaussianFoundations hiding red
open GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField
variable {L K : Lin} [World L] [Tensor K] [ValuedField K] {I ι : Type} [Finite ι] {S T T' pad : Set Site} {m m' : ℕ} {θ ε ε' : ℝ}

def IsTrivial (w : SitedFieldEmbedding L K) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] (X Y : L.Sub ι), ∀ θ > 0, excMod θ (w X) (w Y) = exc X Y

structure Nears (T : Set Site) (P : SubField K) (m : ℕ) (θ ε : ℝ) (X Ψ : ℕ → K.Sub (Unit ⊕ Unit)) : Prop where
  le {α : Type} [Finite α] {n : α → ℕ} {g : α → Equiv.Perm Site} {Z : K.Sub _} : (∀ a, n a < m) → (∀ a, ∀ x ∈ T, g a x = x) → On Tᶜ Z → P Z →
    exc (Z.map (piInr α)) (tuple n g X) ≤ excMod θ (Z.map (piInr α)) (tuple n g Ψ) + Nat.card α * ε
  ge {α : Type} [Finite α] {n : α → ℕ} {g : α → Equiv.Perm Site} {Z : K.Sub _} {s} : (∀ a, n a < m) → (∀ a, ∀ x ∈ T, g a x = x) → On Tᶜ Z → 0 < s → s ≤ 1 →
    excMod (s * θ) (Z.map (piInr α)) (tuple n g Ψ) ≤ excMod (s * θ) (Z.map (piInr α)) (tuple n g X) + Nat.card α * (ε / s + 6 * s)

theorem Nears.of_and {P : SubField K} {X Ψ : ℕ → K.Sub (Unit ⊕ Unit)} (h : ∀ (α : Type) [Finite α] (n : α → ℕ) (g : α → Equiv.Perm Site) (Z : K.Sub _), (∀ a, n a < m) →
    (∀ a, ∀ x ∈ T, g a x = x) → On Tᶜ Z → (P Z → exc (Z.map (piInr α)) (tuple n g X) ≤ excMod θ (Z.map (piInr α)) (tuple n g Ψ) + Nat.card α * ε) ∧ ∀ s, 0 < s → s ≤ 1 →
      excMod (s * θ) (Z.map (piInr α)) (tuple n g Ψ) ≤ excMod (s * θ) (Z.map (piInr α)) (tuple n g X) + Nat.card α * (ε / s + 6 * s)) : Nears T P m θ ε X Ψ :=
  ⟨fun n g z => (h _ _ _ _ n g z).1, fun n g z => (h _ _ _ _ n g z).2 _⟩

section
variable {P : SubField K} {X Ψ : ℕ → K.Sub (Unit ⊕ Unit)} (h : Nears T P m θ ε X Ψ)
include h

theorem Nears.mono (t : T ⊆ T') (l : m' ≤ m) (e : ε ≤ ε') : Nears T' P m' θ ε' X Ψ where
  le n g z p := (h.le (fun a => (n a).trans_le l) (fun a x i => g a x (t i)) (by sites) p).trans (by gcongr)
  ge n g z p s := (h.ge (fun a => (n a).trans_le l) (fun a x i => g a x (t i)) (by sites) p s).trans (by gcongr)

protected theorem Nears.perm (γ : Equiv.Perm Site) : Nears (γ '' T) P m θ ε (fun n => perm γ (X n)) fun n => perm γ (Ψ n) := by
  have e {α : Type} [Finite α] (n : α → ℕ) (g) (X : ℕ → K.Sub (Unit ⊕ Unit)) : (tuple n g fun n => perm γ (X n)) = perm γ (tuple n (γ⁻¹ * g · * γ) X) := by
    simp [tuple, perm_mul]
  have fix {α : Type} {g : α → Equiv.Perm Site} (f : ∀ a, ∀ x ∈ γ '' T, g a x = x) (a) (x) (m : x ∈ T) : (γ⁻¹ * g a * γ) x = x := by simp [f a _ ⟨x, m, rfl⟩]
  have off {ι} [Finite ι] {Z : K.Sub ι} (z : On (γ '' T)ᶜ Z) : On Tᶜ (perm γ⁻¹ Z) := by
    rwa [← on_image_perm (g := γ), perm_perm_inv, Set.image_compl_eq γ.bijective]
  refine ⟨fun {_ _ _ _ Z} n g z p => ?_, fun {_ _ _ _ Z _} n g z p s => ?_⟩ <;> rw [e, e, ← perm_perm_inv γ Z, ← Hom.map_map]
  · simpa only [Emb.excess_hom_eq, excMod_perm] using h.le n (fix g) (off z) (P.perm_mem _ p)
  · simpa only [excMod_perm] using h.ge n (fix g) (off z) p s

end

def HasImitation (w : SitedFieldEmbedding L K) (P : SubField L) (pad : Set Site) (m : ℕ) (θ ε H : ℝ) (Ψ : ℕ → K.Sub (Unit ⊕ Unit)) : Prop :=
  ∃ (X : ℕ → L.Sub _) (T : Set Site), T.Countable ∧ Disjoint pad T ∧ (∀ n, P (X n) ∧ Bdl (X n) ∧ ht (X n) ≤ H) ∧ Nears T w.range m θ ε (fun n => w (X n)) Ψ

def dimAt (θ : ℝ) (A : K.Sub (Unit ⊕ Unit)) : ℝ := len (ball 0) ((sub A).relImage (ball θ) ⊔ ball θ) / θ

theorem dimAt_eq (p : 0 < θ) (A : K.Sub (Unit ⊕ Unit)) : dimAt θ A = excMod θ (Lin.Sub.map (piInr Unit) ⊤) (pi fun _ => A) := by
  rw [dimAt, div_eq_iff p.ne', mul_comm, mul_excMod_piInr (θ := θ) (v := 1) p, show twist (θ - θ) (lat (⊤ : K.Sub (Unit × Unit))) = pi fun _ => ball 0 by simp,
    len_pi _ _ fun _ => ball_within le_sup_right _]; simp

@[simp] theorem dimAt_perm (g) (A : K.Sub (Unit ⊕ Unit)) : dimAt θ (perm g A) = dimAt θ A := by
  rw [dimAt, dimAt, ← len_move g _ ((sub A).relImage _ ⊔ _)]; simp [-len_move]

def IsFlat (l : Filter I) (δ : I → ℝ) (Ψ : I → ℕ → K.Sub (Unit ⊕ Unit)) : Prop := ∀ n, ∀ s > 0, ∀ ε > 0, ∀ᶠ i in l, dimAt (δ i) (Ψ i n) ≤ dimAt (s * δ i) (Ψ i n) + ε

theorem exists_room (c : S.Countable) : ∃ R : Set Site, R.Countable ∧ ∀ T : Set Site, T.Countable → ∃ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) ∧ g '' T ⊆ R := by
  obtain ⟨u, inj, new⟩ := Site.exists_new ℕ c
  refine ⟨S ∪ .range u, c.union (Set.countable_range u), fun T t => ?_⟩
  obtain ⟨f, i⟩ := Set.countable_iff_exists_injOn.1 t
  obtain ⟨h, e⟩ := Site.exists_extend t (inj.comp_injOn i)
  obtain ⟨g, a, b⟩ := Site.exists_glue₂ c (t.mono (Set.sdiff_subset (t := S))) 1 h Set.disjoint_sdiff_right (by simp [Set.disjoint_right, -Set.mem_image_equiv]; grind)
  exact ⟨g, a, by rintro _ ⟨s, m, rfl⟩; by_cases s ∈ S <;> simp_all⟩

variable {𝒰 : Ultrafilter I} {δ B : I → ℝ} {w : SitedFieldEmbedding L K} (triv : IsTrivial w) (V : ValuedProd 𝒰 (fun _ => K) δ) (pos : ∀ᶠ i in 𝒰, 0 < δ i)

def far : SitedFieldEmbedding (FieldUltrapower 𝒰 L) V.K.Res := (red.comp (V.point.comp (w.upow 𝒰).toPoint)).toSitedFieldEmbedding fun ι _ X Y => by
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X; obtain ⟨Y, _, rfl⟩ := exists_ultralimit_eq Y
  have : exc (ulim 𝒰 X) (ulim 𝒰 Y) ≤ exc (red (V.lim fun i => w (X i))) (red (V.lim fun i => w (Y i))) :=
    ge_of_tendsto (tendsto_excMod_zero ..) <| eventually_mem_nhdsWithin.mono fun s (p : 0 < s) =>
      le_of_tendsto_of_tendsto (tendsto_exc_ultralimit 𝒰 X Y) (V.tendsto_excMod_lim pos _ _) (pos.mono fun i q => (triv _ _ _ (mul_pos p q)).ge)
  have r := (w.upow 𝒰).rk_eq (ulim 𝒰 Y)
  simp only [SitedFieldEmbedding.uprod_ultralimit] at r
  simpa [exc, ValuedLimit.lim, r] using this

theorem far_apply (X : (FieldUltrapower 𝒰 L).Sub ι) : far triv V pos X = red (V.point (w.upow 𝒰 X)) := rfl
theorem far_ultralimit_eq_red_lim (X : I → L.Sub ι) [HasLim X] : far triv V pos (ulim 𝒰 X) = red (V.lim fun i => w (X i)) := by simp [far_apply, ValuedLimit.lim]

variable {Ψ : I → ℕ → K.Sub (Unit ⊕ Unit)} [∀ n, HasLim (Ψ · n)] {Δ : ℝ}

include pos in
theorem tendsto_dimAt (p : 0 < Δ) (n) :
    Tendsto (fun i => dimAt (Δ * δ i) (Ψ i n)) 𝒰 (𝓝 (excMod Δ (Lin.Sub.map (piInr Unit) ⊤) (pi fun _ => V.lim (Ψ · n)))) := by
  simpa [ValuedLimit.lim, point_map_piInr] using (V.tendsto_excMod_lim pos (fun _ => Lin.Sub.map (piInr Unit) ⊤) (fun i => pi fun _ => Ψ i n) p).congr'
    (pos.mono fun i q => (dimAt_eq (mul_pos p q) _).symm)

theorem test_le_rk_tuple_far_ultralimit (c : T.Countable) (X : I → ℕ → L.Sub (Unit ⊕ Unit)) [∀ n, HasLim (X · n)] (thick : 0 < Δ)
    (h : ∀ m, ∀ ε > 0, ∀ᶠ i in 𝒰, Nears T w.range m (Δ * δ i) ε (fun n => w (X i n)) (Ψ i)) {α : Type} [Finite α] (n : α → ℕ) {g : α → Equiv.Perm Site} {Z}
    (fix : ∀ a, ∀ s ∈ T, g a s = s) (z : On Tᶜ Z) :
    rk ((tuple n g fun n => (far triv V pos (ulim 𝒰 (X · n))).relImage ⊥) ⊓ Z) ≤ rk ((tuple n g fun n => (red (V.lim (Ψ · n))).relImage ⊥) ⊓ Z) ∧
    ∀ C, far triv V pos C = Z → rk Z - excMod Δ ((V.point (w.upow 𝒰 C)).map (piInr α)) (tuple n g fun n => V.lim (Ψ · n)) ≤
      rk ((tuple n g fun n => (far triv V pos (ulim 𝒰 (X · n))).relImage ⊥) ⊓ Z) := by
  have has {F : Lin} [Tensor F] {α : Type} [Finite α] (n : α → ℕ) (g) (X : I → ℕ → F.Sub (Unit ⊕ Unit)) [∀ n, HasLim (X · n)] : HasLim fun i => tuple n g (X i) := by
    unfold tuple; infer_instance
  have lim {F : Lin} [Tensor F] {α : Type} [Finite α] (n : α → ℕ) (g) (X : I → ℕ → F.Sub (Unit ⊕ Unit)) [∀ n, HasLim (X · n)] :
    (ulim 𝒰 fun i => tuple n g (X i)) = tuple n g fun n => ulim 𝒰 (X · n) := by simp [tuple]
  have small {a : ℝ} {f : ℝ → ℝ} (h : ∀ ε > 0, a ≤ f ε) (c : Continuous f) : a ≤ f 0 := ge_of_tendsto (c.continuousWithinAt (s := .Ioi 0)) (eventually_nhdsWithin_of_forall h)
  obtain ⟨m, b⟩ := (eventually_all.2 fun a => eventually_gt_atTop (n a)).exists
  constructor
  · obtain ⟨Z, _, o, rfl⟩ : ∃ Y : I → K.Sub (α × Unit), HasLim Y ∧ (∀ i, On Tᶜ (Y i)) ∧ red (V.lim Y) = Z := by
      obtain ⟨Y, rfl⟩ := red_surjective Z
      obtain ⟨U, sub, cU, z⟩ := On.exists_countable z
      obtain ⟨γ, U', e, -, -, d, o⟩ := exists_perm_fresh cU c Y
      obtain ⟨Y', a, b, eq⟩ := V.exists_lim_off (Y := perm γ Y) c (by clear * - o d sub; sites)
      exact ⟨Y', a, b, by simpa [eq] using On.fixed z e⟩
    have : exc (red (V.lim fun i => (Z i).map (piInr α))) (red (V.lim fun i => tuple n g (Ψ i))) ≤
        exc (red (V.lim fun i => (Z i).map (piInr α))) (red (V.lim fun i => tuple n g fun n => w (X i n))) + Nat.card α * (6 * (0 / Δ)) := by
      refine le_of_tendsto_of_tendsto (tendsto_excMod_zero ..)
        ((tendsto_excMod_zero ..).add ((((tendsto_id.mono_left nhdsWithin_le_nhds).div_const _).const_mul _).const_mul _)) ?_
      filter_upwards [Ioc_mem_nhdsGT thick] with s ⟨p, l⟩
      have q := div_pos p thick
      simpa [thick.ne'] using small (f := fun ε => _ + Nat.card α * (ε / (s / Δ) + 6 * (s / Δ))) (fun ε e => le_of_tendsto_of_tendsto
        (V.tendsto_excMod_lim pos (fun i => (Z i).map (piInr α)) (fun i => tuple n g (Ψ i)) (mul_pos q thick))
        ((V.tendsto_excMod_lim pos (fun i => (Z i).map (piInr α)) (fun i => tuple n g fun n => w (X i n)) (mul_pos q thick)).add_const _)
        ((h m ε e).mono fun i h => by simpa only [mul_assoc] using h.ge b fix (o i) q ((div_le_one thick).2 l))) (by fun_prop)
    simp only [ValuedLimit.lim, ultralimit_map₂, point_map_piInr, lim, point_tuple, rankModulo_map_piInr_tuple, far_ultralimit_eq_red_lim, zero_div] at this ⊢
    linarith
  rintro C rfl
  obtain ⟨Z, _, o, rfl⟩ := exists_ultralimit_on ((far triv V pos).on_iff.1 z)
  have := small (f := fun ε => _ + Nat.card α * ε) (fun ε e => le_of_tendsto_of_tendsto (tendsto_exc_ultralimit 𝒰 (fun i => (w (Z i)).map (piInr α)) fun i => tuple n g fun n => w (X i n))
    ((V.tendsto_excMod_lim pos (fun i => (w (Z i)).map (piInr α)) (fun i => tuple n g (Ψ i)) thick).add_const _)
    ((h m ε e).mono fun i h => h.le b fix (w.on (o i)) (w.range_self _))) (by fun_prop)
  grw [← V.point.excess_spec_le, ← red.excess_spec_le] at this
  simp only [ValuedLimit.lim, ultralimit_map₂, lim, point_map_piInr, point_tuple, rankModulo_map_piInr_tuple, far_ultralimit_eq_red_lim, SitedFieldEmbedding.uprod_ultralimit] at this ⊢
  linarith

variable [Unbounded (𝒰 : Filter I)] {P : SubField L} (c : pad.Countable)

variable (𝒰 B P) in
structure IsLow (Z : I → L.Sub ι) : Prop where
  hasLim : HasLim Z
  mem (i) : P (Z i) ∧ Bdl (Z i)
  low : ∀ ε > 0, ∀ᶠ i in 𝒰, ht (Z i) ≤ ε * B i

include c

theorem exists_nears (h : ∀ m, ∀ ε > 0, ∀ᶠ i in 𝒰, HasImitation w P pad m (δ i) ε (ε * B i) (Ψ i)) : ∃ (X : I → ℕ → L.Sub (Unit ⊕ Unit)) (T : Set Site), T.Countable ∧
    Disjoint pad T ∧ (∀ n, IsLow 𝒰 B P (X · n)) ∧ ∀ m, ∀ ε > 0, ∀ᶠ i in 𝒰, Nears T w.range m (δ i) ε (fun n => w (X i n)) (Ψ i) := by
  choose U cU oU using fun n => HasLim.exists_on (Ψ · n)
  obtain ⟨R, cR, room⟩ := exists_room (c.union (Set.countable_iUnion cU))
  let A := {X : ℕ → L.Sub (Unit ⊕ Unit) // ∀ n, (P (X n) ∧ Bdl (X n)) ∧ On R (X n)}
  have : Nonempty A := ⟨⊥, fun _ => ⟨⟨P.bot, Bdl.bot⟩, (On R).bot⟩⟩
  obtain ⟨X, x⟩ := exists_diagonal_pos (l := 𝒰) (A := fun _ => A)
    (p := fun ε i X => (∀ n, ht (X.1 n) ≤ ε * B i) ∧ Nears (R \ pad) w.range ⌈ε⁻¹⌉₊ (δ i) ε (fun n => w (X.1 n)) (Ψ i))
    (fun ε e => (h ⌈ε⁻¹⌉₊ ε e).mono fun i ⟨X, T, cT, d, x, near⟩ => by
      obtain ⟨T', cT', o⟩ := exists_on_family X
      obtain ⟨g, fix, le⟩ := room _ (cT.union cT')
      rw [Set.image_union, Set.union_subset_iff] at le
      rw [← Set.disjoint_image_iff g.injective, Site.image_of_fix fun s m => fix s (.inl m)] at d
      refine ⟨⟨fun n => perm g (X n), fun n => ⟨⟨P.perm_mem g (x n).1, Invariant.bdl_perm g (x n).2.1⟩, On.mono (On.image (o n) g) le.2⟩⟩,
        fun n => (Invariant.ht_perm g (x n).2.1).trans_le (x n).2.2, ?_⟩
      simpa only [w.map_perm, fun n => On.fixed (On.inr (On.mono (oU n i) (Set.subset_iUnion U n))) fix] using
        (near.perm g).mono (Set.subset_sdiff.2 ⟨le.1, d.symm⟩) le_rfl le_rfl)
    fun {_ _ i X} e l h => have := nonneg_of_mul_nonneg_right ((ht_nonneg (X.2 0).1.2).trans (h.1 0)) e
      ⟨fun n => (h.1 n).trans (by gcongr), h.2.mono le_rfl (by gcongr) l⟩
  refine ⟨fun i => X i, R \ pad, cR.mono Set.sdiff_subset, Set.disjoint_sdiff_right,
    fun n => ⟨.of_on cR fun i => ((X i).2 n).2, fun i => ((X i).2 n).1, fun ε e => (x ε e).mono fun _ h => h.1 n⟩, fun m ε e => ?_⟩
  obtain ⟨η, b, p, l⟩ := (((tendsto_nat_ceil_atTop.comp tendsto_inv_nhdsGT_zero).eventually_ge_atTop m).and (Ioc_mem_nhdsGT e)).exists
  exact (x η p).mono fun _ h => h.2.mono le_rfl b l

theorem exists_covers (flat : IsFlat 𝒰 δ Ψ) (h : ∀ Δ ∈ Set.Ioc 0 1, ∀ m, ∀ ε > 0, ∀ᶠ i in 𝒰, HasImitation w P pad m (Δ * δ i) ε (ε * B i) (Ψ i)) (cS : S.Countable) (d : Disjoint pad S) :
    ∃ (X : ℕ → I → ℕ → L.Sub (Unit ⊕ Unit)) (T : Set Site), T.Countable ∧ Disjoint pad T ∧ S ⊆ T ∧ (∀ j n, IsLow 𝒰 B P (X j · n)) ∧
      Covers T (far triv V pos).range (fun j n => (far triv V pos (ulim 𝒰 (X j · n))).relImage ⊥) fun n => (red (V.lim (Ψ · n))).relImage ⊥ := by
  obtain ⟨Δ, -, m, zero⟩ := exists_seq_strictAnti_tendsto' (one_pos (α := ℝ))
  choose X T cT dT low near using fun j => exists_nears c (h (Δ j) ⟨(m j).1, (m j).2.le⟩)
  have has (j n) := (low j n).hasLim
  have cU := cS.union (Set.countable_iUnion cT)
  have tests (j) (α : Type) [Finite α] (n : α → ℕ) (g Z) := test_le_rk_tuple_far_ultralimit (g := g) (Z := Z) triv V pos cU (X j) (m j).1
    (fun m ε e => (near j m ε e).mono fun _ h => h.mono (Set.subset_union_of_subset_right (Set.subset_iUnion T j) _) le_rfl le_rfl) n
  refine ⟨X, _, cU, d.union_right (Set.disjoint_iUnion_right.2 dT), Set.subset_union_left, low, fun j n => ?_, fun j α _ n g Z fix z => (tests j α n g Z fix z).1,
    fun {α} _ n g Z fix z i => ?_⟩
  · obtain ⟨a, b⟩ := tests j Unit (fun _ => n) 1 ⊤ (by simp) (On _).top
    specialize b ⊤ (by simp)
    have := (excMod_mono _ _ (m j).2.le (m j).1).trans <| ge_of_tendsto (tendsto_excMod_zero ..) <| eventually_nhdsWithin_of_forall fun s p =>
      le_of_forall_pos_le_add fun ε e => le_of_tendsto_of_tendsto (tendsto_dimAt (Ψ := Ψ) V pos one_pos n) ((tendsto_dimAt (Ψ := Ψ) V pos p n).add_const ε)
        (by simpa only [one_mul, EventuallyLE] using flat n s p ε e)
    have e := rankModulo_map_piInr_tuple ⊤ (fun _ : Unit => n) 1 fun n => red (V.lim (Ψ · n))
    simp [tuple, perm_one, point_map_piInr] at a b this e
    linarith
  obtain ⟨C, rfl⟩ := (SitedFieldEmbedding.range_apply _).1 i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds (fun j => (tests j α n g _ fix z).2 C rfl) fun j => (tests j α n g _ fix z).1
  simpa only [point_map_piInr, point_tuple, rankModulo_map_piInr_tuple, far_apply, sub_sub_cancel, Function.comp_def] using
    ((tendsto_excMod_zero ((V.point (w.upow 𝒰 C)).map (piInr α)) (tuple n g fun n => V.lim (Ψ · n))).comp
      (tendsto_nhdsWithin_iff.2 ⟨zero, .of_forall fun j => (m j).1⟩)).const_sub (rk (far triv V pos C))

end RankTwoForms.Heights.Thick
