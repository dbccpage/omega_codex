import Gln.GaussianModel.RankTwo.Points.RandomPoints.LoebMeasure
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Basic
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField
variable {I P Q α ι κ : Type} [Finite ι] [Finite κ] {𝒰 : Ultrafilter I}

def Loeb.IsLim (𝒰 : Ultrafilter I) (F : (I → P) → ℝ) : Prop := ∃ f : I → P → ℝ, ∀ x, Tendsto (fun i => f i (x i)) 𝒰 (𝓝 (F x))

theorem Loeb.IsLim.const (c : ℝ) : IsLim 𝒰 fun _ : I → P => c := ⟨fun _ _ => c, fun _ => tendsto_const_nhds⟩

theorem Loeb.IsLim.sub {F G : (I → P) → ℝ} : IsLim 𝒰 F → IsLim 𝒰 G → IsLim 𝒰 fun x => F x - G x :=
  fun ⟨f, s⟩ ⟨g, t⟩ => ⟨f - g, fun x => (s x).sub (t x)⟩

theorem Loeb.IsLim.max {F G : (I → P) → ℝ} : IsLim 𝒰 F → IsLim 𝒰 G → IsLim 𝒰 fun x => max (F x) (G x) :=
  fun ⟨f, s⟩ ⟨g, t⟩ => ⟨f ⊔ g, fun x => (s x).max (t x)⟩

theorem Loeb.measurableSet_exists [Unbounded (𝒰 : Filter I)] [MeasurableSpace (I → P)] [Loeb (fun _ => P) 𝒰] [Nonempty Q] {F : ℕ → (I → P × Q) → ℝ}
    (h : ∀ n, IsLim 𝒰 (F n)) : MeasurableSet {x : I → P | ∃ y : I → Q, ∀ n, F n (fun i => (x i, y i)) ≤ 0} := by
  choose f t using h
  convert MeasurableSet.iInter fun s : Finset (ℕ × ℕ) => measurableSet 𝒰 fun i (x : P) => ∃ y, ∀ n ∈ s, f n.1 i (x, y) ≤ 1 / (n.2 + 1)
  refine Set.ext fun x => ⟨fun ⟨y, h⟩ => Set.mem_iInter.2 fun s => ?_, fun h => ?_⟩
  · exact (s.eventually_all.2 fun n _ => (t n.1 _).eventually_le_const ((h _).trans_lt (Nat.one_div_pos_of_nat (n := n.2)))).mono fun _ h => ⟨_, h⟩
  obtain ⟨y, h⟩ := exists_diagonal (l := (𝒰 : Filter I)) (p := fun (n : ℕ × ℕ) i y => f n.1 i (x i, y) ≤ 1 / (n.2 + 1)) fun s => (Set.mem_iInter.1 h s).out
  exact ⟨y, fun n => ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun k => le_of_tendsto (t n _) (h (n, k))⟩

namespace ValuedLimit
variable {L : Lin} [Tensor L] {t : I → Tests L} (V : ValuedLimit 𝒰 (fun _ => L) t)

theorem exists_lifting_sites {S : Set Site} (c : S.Countable) : ∃ U : Set Site, U.Countable ∧
    ∀ {ι : Type} [Finite ι] {Y : V.K.Sub ι}, On S Y → ∃ X : I → {X : L.Sub ι // On U X}, V.lim (X ·) = Y := by
  obtain ⟨R, off, r, n⟩ := Set.Infinite.exists_subset_countable_infinite (s := Sᶜ) fun f =>
    Cardinal.not_countable_real (Set.union_compl_self S ▸ c.union f.countable)
  refine ⟨S ∪ R, c.union r, fun {_ _ Y} y => ?_⟩
  obtain ⟨X, h, rfl⟩ := V.exists_lim Y
  obtain ⟨T, d, o⟩ := h.exists_on
  have d : (T \ S).Countable := d.mono sdiff_le
  obtain ⟨f, inj⟩ := Set.countable_iff_exists_injOn.1 d
  obtain ⟨g, e⟩ := Site.exists_extend d ((Subtype.val_injective.comp n.natEmbedding.injective).comp_injOn inj)
  have l : g '' (T \ S) ⊆ R := Set.image_subset_iff.2 fun s m => by simp [e s m]
  obtain ⟨k, a, b⟩ := Site.exists_glue₂ c d 1 g disjoint_sdiff_self_right (by simpa using disjoint_compl_right.mono_right (l.trans off))
  refine ⟨fun i => ⟨perm k (X i), On.mono (On.image (o i) k) ?_⟩, (V.lim_perm X k).trans (On.fixed y a)⟩
  rintro _ ⟨s, m, rfl⟩
  exact (em (s ∈ S)).imp (fun h => by rwa [a s h]) fun h => b s ⟨m, h⟩ ▸ l ⟨s, ⟨m, h⟩, rfl⟩

def IsLim (A : (I → P) → V.K.Sub ι) : Prop := ∃ (X : I → P → L.Sub ι) (S : Set Site), S.Countable ∧ (∀ i z, On S (X i z)) ∧
  (fun x => V.lim fun i => X i (x i)) = A

def Definable (A : (I → P) → V.K.Sub ι) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (B : (I → P) → V.K.Sub κ) (R : V.K.Sub (κ ⊕ ι)), V.IsLim B ∧ (fun x => R.relImage (B x)) = A

variable {V} {A A' : (I → P) → V.K.Sub ι} {B : (I → P) → V.K.Sub κ} {θ : ℝ}

namespace IsLim

theorem const (C : V.K.Sub ι) : V.IsLim fun _ : I → P => C := by
  obtain ⟨X, h, rfl⟩ := V.exists_lim C
  obtain ⟨S, c, o⟩ := h.exists_on
  exact ⟨fun i _ => X i, S, c, fun i _ => o i, rfl⟩

theorem comp (h : V.IsLim A) (e : I → Q → P) : V.IsLim fun y : I → Q => A fun i => e i (y i) := by
  obtain ⟨X, S, c, o, rfl⟩ := h
  exact ⟨fun i y => X i (e i y), S, c, fun _ _ => o .., rfl⟩

theorem prod (h : V.IsLim A) (k : V.IsLim B) : V.IsLim fun x => (A x).prod (B x) := by
  obtain ⟨⟨X, S, c, o, rfl⟩, Y, T, d, u, rfl⟩ := And.intro h k
  refine ⟨fun i z => (X i z).prod (Y i z), S ∪ T, c.union d, fun i z => Class.prod _ (On.mono (o i z) (by simp)) (On.mono (u i z) (by simp)), funext fun x => ?_⟩
  have := HasLim.of_on c fun i => o i (x i); have := HasLim.of_on d fun i => u i (x i)
  exact V.lim_prod ..

theorem perm (h : V.IsLim A) (g) : V.IsLim fun x => perm g (A x) := by
  obtain ⟨X, S, c, o, rfl⟩ := h
  exact ⟨fun i z => GaussianFoundations.perm g (X i z), _, c.image g, fun i z => On.image (o i z) g, funext fun x => have := HasLim.of_on c fun i => o i (x i); V.lim_perm ..⟩

theorem test (h : V.IsLim A) (f : Mat ι κ) (p : 0 < θ) : Loeb.IsLim 𝒰 fun x => test θ f (A x) := by
  obtain ⟨X, S, c, o, rfl⟩ := h
  exact ⟨fun i z => t i θ f (X i z), fun x => have := HasLim.of_on c fun i => o i (x i); V.tendsto_test_lim f _⟩

theorem excMod (h : V.IsLim A) (k : V.IsLim A') (p : 0 < θ) : Loeb.IsLim 𝒰 fun x => excMod θ (A x) (A' x) := by
  obtain ⟨⟨X, S, c, o, rfl⟩, Y, T, d, u, rfl⟩ := And.intro h k
  exact ⟨fun i z => (t i).exc θ (X i z) (Y i z), fun x =>
    have := HasLim.of_on c fun i => o i (x i); have := HasLim.of_on d fun i => u i (x i); V.tendsto_excMod _ _⟩

theorem exists_on (h : V.IsLim A) : ∃ S : Set Site, S.Countable ∧ ∀ x, On S (A x) := by
  obtain ⟨X, S, c, o, rfl⟩ := h
  exact ⟨S, c, fun x => have := HasLim.of_on c fun i => o i (x i); V.on_lim (.of_forall fun _ => o ..)⟩

theorem definable (h : V.IsLim A) : V.Definable A := ⟨ι, ‹_›, A, relOfMat 1, h, by simp⟩

end IsLim

namespace Definable

theorem const (C : V.K.Sub ι) : V.Definable fun _ : I → P => C := (IsLim.const C).definable

theorem comp (h : V.Definable A) (e : I → Q → P) : V.Definable fun y : I → Q => A fun i => e i (y i) := by
  obtain ⟨_, _, B, R, h, rfl⟩ := h
  exact ⟨_, _, _, R, h.comp e, rfl⟩

theorem image (h : V.Definable A) (S : V.K.Sub (ι ⊕ κ)) : V.Definable fun x => S.relImage (A x) := by
  obtain ⟨_, _, B, R, h, rfl⟩ := h
  exact ⟨_, _, B, S.relComp R, h, by simp⟩

theorem prod (h : V.Definable A) (k : V.Definable B) : V.Definable fun x => (A x).prod (B x) := by
  obtain ⟨⟨_, _, A, R, a, rfl⟩, _, _, B, S, b, rfl⟩ := And.intro h k
  exact ⟨_, _, _, R.relProd S, a.prod b, by simp⟩

theorem perm (h : V.Definable A) (g) : V.Definable fun x => perm g (A x) := by
  obtain ⟨_, _, B, R, h, rfl⟩ := h
  exact ⟨_, _, _, GaussianFoundations.perm g R, h.perm g, by simp⟩

theorem map (h : V.Definable A) (f : Mat ι κ) : V.Definable fun x => (A x).map f := by simpa using h.image (relOfMat f)

theorem comap (h : V.Definable B) (f : Mat ι κ) : V.Definable fun x => (B x).comap f := by simpa using h.image (relOfMat f).relSymm

theorem inf (h : V.Definable A) (k : V.Definable A') : V.Definable fun x => A x ⊓ A' x := by
  convert (h.prod k).comap (.pair (1 : Mat ι ι) (1 : Mat ι ι)); ext; simp

theorem sup (h : V.Definable A) (k : V.Definable A') : V.Definable fun x => A x ⊔ A' x := by
  convert (h.prod k).map ((1 : Mat ι ι).comp .fst + .snd) with x
  exact ((map_prod_comp_add _ (A x) (A' x)).trans (by simp)).symm

theorem relImage {R : (I → P) → V.K.Sub (ι ⊕ κ)} (k : V.Definable R) (h : V.Definable A) : V.Definable fun x => (R x).relImage (A x) :=
  ((h.comap _).inf k).map _

theorem finsetInf {A : α → (I → P) → V.K.Sub ι} (h : ∀ a, V.Definable (A a)) (s : Finset α) : V.Definable fun x => s.inf (A · x) := by
  induction s using Finset.cons_induction with
  | empty => exact const ⊤
  | cons a s _ k => simpa only [Finset.inf_cons] using (h a).inf k

theorem finsetSup {A : α → (I → P) → V.K.Sub ι} (h : ∀ a, V.Definable (A a)) (s : Finset α) : V.Definable fun x => s.sup (A · x) := by
  induction s using Finset.cons_induction with
  | empty => exact const ⊥
  | cons a s _ k => simpa only [Finset.sup_cons] using (h a).sup k

theorem sigma [Finite α] {ι : α → Type} [∀ a, Finite (ι a)] {A : ∀ a, (I → P) → V.K.Sub (ι a)} (h : ∀ a, V.Definable (A a)) :
    V.Definable fun x => sigma (A · x) := by
  have := Fintype.ofFinite α
  convert finsetInf (fun a => (h a).comap (.pull (Sigma.mk a))) .univ; ext; simp

theorem block [Finite α] {β : Type} {A : (I → P) → β → V.K.Sub ι} (h : ∀ b, V.Definable (A · b)) (p) (m : α → β) : V.Definable fun x => blockOf (A x) p m :=
  sigma fun _ => (h _).perm _

theorem eval {Ω : Lin} {k : Class Ω} {s : α → Type} [∀ a, Finite (s a)] {A : (I → P) → ∀ a, V.K.Sub (s a)} (h : ∀ a, V.Definable (A · a)) (j) (e : Expr k s ι) :
    V.Definable fun x => e.eval j (A x) := by
  cases e; exact (sigma fun _ => h _).image _

variable [Unbounded (𝒰 : Filter I)] [MeasurableSpace (I → P)] [Loeb (fun _ => P) 𝒰]

theorem measurable_test (h : V.Definable A) (f : Mat ι κ) (p : 0 < θ := by positivity) : Measurable fun x => test θ f (A x) := by
  obtain ⟨μ, _, B, R, h, rfl⟩ := h
  have h : V.IsLim fun x => (B x).comap (.fst : Mat (μ ⊕ ι) μ) := by convert h.prod (.const (⊤ : V.K.Sub ι)); ext; simp
  obtain ⟨⟨S, c, o⟩, S', c', o'⟩ := And.intro h.exists_on (IsLim.const (P := P) R).exists_on
  obtain ⟨U, u, lift⟩ := V.exists_lifting_sites (c.union c')
  let Q := {X : L.Sub (μ ⊕ ι) // On U X} × {X : L.Sub ι // On U X}
  have : Nonempty Q := ⟨⟨⊤, Class.top _⟩, ⊤, Class.top _⟩
  have a : V.IsLim fun y : I → P × Q => V.lim fun i => (y i).2.1.1 := ⟨fun _ y => y.2.1, U, u, fun _ y => y.2.1.2, rfl⟩
  have b : V.IsLim fun y : I → P × Q => V.lim fun i => (y i).2.2.1 := ⟨fun _ y => y.2.2, U, u, fun _ y => y.2.2.2, rfl⟩
  have deep : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine measurable_of_Ioi fun r => ?_
  convert MeasurableSet.iUnion fun d : ℕ × ℕ => Loeb.measurableSet_exists fun n =>
    (((a.excMod (h.comp fun _ => Prod.fst) n.cast_add_one_pos).max (a.excMod (.const R) n.cast_add_one_pos)).max
      ((Loeb.IsLim.const (r + 2 * (1 / (d.1 + 1)))).sub (b.test f p))).max
      ((((a.prod b).test (Mat.snd.comp .fst + .snd) n.cast_add_one_pos).sub (a.test .snd d.2.cast_add_one_pos)).sub (.const (1 / (d.1 + 1))))
  ext x
  simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_ofPred_eq, max_le_iff, sub_nonpos]
  constructor
  · intro l
    have on : On (S ∪ S') ((B x).comap .fst ⊓ R) := Class.inf _ (On.mono (o x) (by simp)) (On.mono (o' x) (by simp))
    obtain ⟨⟨X, e⟩, X', e'⟩ := And.intro (lift on) (lift (Y := R.relImage (B x)) (Class.map _ on))
    obtain ⟨d, small⟩ := exists_nat_one_div_lt (half_pos (sub_pos.2 l))
    obtain ⟨N, near⟩ := (((tendsto_test_atTop .snd ((B x).comap .fst ⊓ R)).comp deep).eventually_const_le (sub_lt_self _ (Nat.one_div_pos_of_nat (n := d)))).exists
    refine ⟨(d, N), fun i => (X i, X' i), fun n => ?_⟩
    simp only [e, e']
    refine ⟨⟨⟨(excMod_of_le inf_le_left).le, (excMod_of_le inf_le_right).le⟩, by linarith⟩, ?_⟩
    grw [test_le_rk_map _ (Lin.Sub.prod _ _) n.cast_add_one_pos, map_prod_comp_add, Lin.Sub.relImage, sup_idem]
    exact sub_le_comm.1 near
  rintro ⟨⟨d, N⟩, y, l⟩
  generalize V.lim (fun i => (y i).1.1) = Z, V.lim (fun i => (y i).2.1) = Z' at l
  have le {X} (h : ∀ n : ℕ, excMod (n + 1) Z X ≤ 0) : Z ≤ X :=
    excess_eq_zero₂.1 ((le_of_tendsto' ((tendsto_excMod_atTop Z X).comp deep) h).antisymm (exc_nonneg ..))
  have near := le_of_tendsto' (((tendsto_test_atTop _ _).comp deep).sub_const _) fun n => (l n).2
  grw [map_prod_comp_add, test_le_rk_map _ _ N.cast_add_one_pos, sup_comm] at near
  have := test_le_add_excess f Z' (Z.map .snd) p
  have mono : test θ f (Z.map .snd) ≤ test θ f (R.relImage (B x)) :=
    test_le_test f p le_rfl (Lin.Sub.map_mono _ (le_inf (le fun n => (l n).1.1.1) (le fun n => (l n).1.1.2)))
  rw [exc] at this
  linarith [(l 0).1.2, Nat.one_div_pos_of_nat (α := ℝ) (n := d)]

theorem measurable_rk (h : V.Definable A) : Measurable fun x => rk (A x) := by
  simpa using measurable_of_tendsto_metrizable (fun n => h.measurable_test (1 : Mat ι ι) n.cast_add_one_pos) <| tendsto_pi_nhds.2 fun x =>
    (tendsto_test_atTop (1 : Mat ι ι) (A x)).comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

theorem measurable_rk_map_red (h : V.Definable A) (f : Mat ι κ) : Measurable fun x => rk ((red (A x)).map f) :=
  measurable_of_tendsto_metrizable (fun n => h.measurable_test f (Nat.one_div_pos_of_nat (n := n))) <| tendsto_pi_nhds.2 fun _ =>
    (tendsto_test_zero _ _).comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun _ => Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)

variable (h : V.Definable A) (k : V.Definable A')
include h k

theorem measurable_excess₂ : Measurable fun x => exc (A x) (A' x) := (h.sup k).measurable_rk.sub k.measurable_rk

theorem measurable_dist : Measurable fun x => dist (A x) (A' x) := (h.measurable_excess₂ k).add (k.measurable_excess₂ h)

theorem measurableSet_eq : MeasurableSet {x | A x = A' x} := by simpa [Set.preimage] using h.measurable_dist k (measurableSet_singleton 0)

theorem measurable_excMod (p : 0 < θ := by positivity) : Measurable fun x => excMod θ (A x) (A' x) := by
  simp only [excMod_eq_test _ _ p]; exact ((h.prod k).measurable_test _).sub k.measurable_rk

theorem measurable_distMod (p : 0 < θ := by positivity) : Measurable fun x => distMod θ (A x) (A' x) := (h.measurable_excMod k).add (k.measurable_excMod h)

theorem measurable_excess_red : Measurable fun x => exc (red (A x)) (red (A' x)) := by
  exact measurable_of_tendsto_metrizable (fun n => h.measurable_excMod k (Nat.one_div_pos_of_nat (n := n))) <| tendsto_pi_nhds.2 fun _ =>
    (tendsto_excMod_zero _ _).comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun _ => Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩)

omit k in
theorem measurable_rk_red_inf (C : V.K.Res.Sub ι) : Measurable fun x => rk (red (A x) ⊓ C) := by
  obtain ⟨C, rfl⟩ := red_surjective C
  simpa [excess_eq_rank_sub_rank_inf₂] using h.measurable_rk.fun_sub (h.measurable_excess_red (const C))

end Definable
end ValuedLimit
end RankTwoForms
