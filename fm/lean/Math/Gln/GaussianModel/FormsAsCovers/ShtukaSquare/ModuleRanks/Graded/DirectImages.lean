import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.SingleTranslates
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.RationalGenerators
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.Defs

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Layer
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand Diagonal Image Steady Square
open QuaternionForms hiding red ulim
open Grand.Variety (ev od late)
open GaussianFoundations.TestsBoundedBy (even odd)
open Gens (all)
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground termwise termwise_const)
open scoped ENNReal NNReal FormsAsCovers.Blur.True
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {Ω Ω' : Type}

section
variable {R Λ W 𝔻 : Type} [Ring R] [Ring Λ] [AddCommGroup W] [Module R W] [Module Λ W] [SMulCommClass R Λ W] [AddCommGroup 𝔻] [DecidableEq Ω]

def columnSet (φ : Ω' → Ω) (A : Ω → Set (𝔻 × R)) : Set (𝔻 × (Ω' → R)) := ⋃ ω, (fun p => (p.1, fun i => if φ i = ω then p.2 else 0)) '' A ω

theorem spanOf_columnSet [Finite Ω] (Γ : 𝔻 → Submodule Λ W) (φ : Ω' → Ω) (A : Ω → Set (𝔻 × R)) (D) : spanOf Γ (columnSet φ A) D =
    (Submodule.pi .univ fun ω => ⨆ p ∈ A ω, (Γ (D - p.1)).map (DistribSMul.toLinearMap Λ W p.2)).map (.funLeft Λ W φ) := by
  simp only [spanOf, columnSet, iSup_iUnion, iSup_image, ← Submodule.iSup_map_single, Submodule.map_iSup, ← Submodule.map_comp]
  refine iSup_congr fun ω => biSup_congr fun p _ => ?_
  congr 1; ext ξ i; by_cases e : φ i = ω <;> simp [e]

theorem spanOf_sup (Γ : 𝔻 → Submodule Λ W) (A B : Set (𝔻 × (Ω' → R))) (D) : spanOf Γ (A ∪ B) D = spanOf Γ A D ⊔ spanOf Γ B D := iSup_union

@[simp] theorem map_funLeft_id (Z : Submodule Λ (Ω' → W)) : Z.map (.funLeft Λ W id) = Z := Z.map_id

variable (S : Square L n) {φ : Ω' → Ω} {𝔞 𝔞₀ : Ω → Gens S.R} {𝔞' 𝔞₁ 𝔟' 𝔟₁ : Ω' → Gens S.R} {D : ℝ × ℝ}

abbrev ideals (𝔞 : Ω → Gens S.R) (D : ℝ × ℝ) : Submodule S.Λ (Ω → S.Amb) := .pi .univ fun ω => S.space₂.ideal S.Γ (𝔞 ω) D

def gap (φ : Ω' → Ω) (𝔞 : Ω → Gens S.R) (𝔞' 𝔟' : Ω' → Gens S.R) (D : ℝ × ℝ) : ℝ≥0∞ := S.G (ideals S 𝔞' D) ((ideals S 𝔞 D).map (.funLeft _ _ φ) ⊔ ideals S 𝔟' D)

variable {S} [Fintype Ω] [Fintype Ω']
omit [DecidableEq Ω]

theorem respects_mem {φ : S.R ≃+* S.R} (h : S.space₂.Respects ⊥ φ) {f} (m : f ∈ S.sec D) : φ f ∈ S.sec D := h.mem ⟨(D, f), m, rfl⟩

theorem gap_id : gap S id 𝔞₁ 𝔞' 𝔟' D = ∑ i, S.space₂.excess (𝔞' i) (𝔞₁ i ∪ 𝔟' i) D := by
  classical
  refine .trans (congrArg (S.G (ideals S 𝔞' D)) (?_ : _ = ideals S (fun i => 𝔞₁ i ∪ 𝔟' i) D)) (S.G.pi ..)
  simp only [map_funLeft_id, ideals, ← Submodule.iSup_map_single (φ := fun _ : Ω' => S.Amb), Space₂.ideal_union, Submodule.map_sup, iSup_sup_eq]

theorem gap_le (a : ∀ ω, S.space₂.excess (𝔞 ω) (𝔞₀ ω) D = 0) (a' : ∀ i, S.space₂.excess (𝔞₁ i) (𝔞' i) D = 0) (b : ∀ i, S.space₂.excess (𝔟' i) (𝔟₁ i) D = 0) :
    gap S φ 𝔞₀ 𝔞₁ 𝔟₁ D ≤ gap S φ 𝔞 𝔞' 𝔟' D := by
  have z {Ω} [Fintype Ω] {𝔞 𝔟 : Ω → Gens S.R} (h : ∀ ω, S.space₂.excess (𝔞 ω) (𝔟 ω) D = 0) : S.G (ideals S 𝔞 D) (ideals S 𝔟 D) ≤ 0 :=
    ((S.G.pi ..).trans (Finset.sum_eq_zero fun ω _ => h ω)).le
  exact (S.G.triangle ..).trans <| (add_le_of_nonpos_left (z a')).trans <| (S.G.triangle ..).trans <| add_le_of_nonpos_right <|
    (S.G.sup_sup ..).trans (add_nonpos ((S.G.map_le ..).trans (z a)) (z b))

end

variable {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)} {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V}
  {A₀ : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} {Q : HodgeSquare M} [NeZero (2 * frank n - 2)] {γ : ℕ → V}
  {mem : ∀ i, (γ i).1 ∈ thetas n}
local notation "𝕊" => Q.square mem
local notation "𝕐" => M.X.geometry.toSpace
set_option maxHeartbeats 1600000
variable {y : Bool} {ν : ℝ} {τ t T : ℚ} {𝓢 : Graded (ℚ × ℚ) (Q.square mem).R} {Φ Φ' : ℚ × ℚ → ℚ × ℚ → (Q.square mem).R → M.X.Lim} {r r' ε ε' η : ℝ≥0∞}

def img (y : Bool) (Φ : ℚ × ℚ → ℚ × ℚ → (𝕊).R → M.X.Lim) (t : ℚ) (A : Set ((ℚ × ℚ) × (𝕊).R)) : Set (ℚ × M.X.Lim) :=
  (fun p => (second y p.1, Φ (both y t 0 - p.1) (both y t 0) p.2)) '' A

section
variable (h : IsDirect Q mem y ν τ 𝓢 Φ) {A B : Set ((ℚ × ℚ) × (Q.square mem).R)}
include h

theorem img_shift {p} (m : p ∈ 𝓢.all) (t T) : Φ (both y t T - p.1) (both y t T) p.2 = Φ (both y t 0 - p.1) (both y t 0) p.2 :=
  h.shift (Graded.mem_sub m _) (Graded.mem_sub m _) (by cases y <;> rfl) (by cases y <;> rfl)

theorem img_mem (sub : A ⊆ 𝓢.all) : ∀ p ∈ img y Φ t A, p.2 ∈ Blur.sec M.X.Lim p.1 := Set.forall_mem_image.2 fun p m => by
  have := h.mem_sec (Graded.mem_sub (sub m) (both y t 0))
  rwa [show second y (both y t 0) - second y (both y t 0 - p.1) = second y p.1 by cases y <;> simp] at this

theorem gap_img [Finite Ω] [Finite Ω'] (le : t ≤ τ) (φ : Ω' → Ω) {A : Ω → _} {A' B' : Ω' → _} (a : ∀ ω, A ω ⊆ 𝓢.all) (a' : ∀ i, A' i ⊆ 𝓢.all) (b : ∀ i, B' i ⊆ 𝓢.all) (T) :
    (𝕐).G (directSumIdeal 𝕐 (img y Φ t <| A' ·) T) ((directSumIdeal 𝕐 (img y Φ t <| A ·) T).map (.funLeft _ _ φ) ⊔ directSumIdeal 𝕐 (img y Φ t <| B' ·) T) =
      .ofReal (ν / M.X.tower.v) * gap 𝕊 φ (gens <| A ·) (gens <| A' ·) (gens <| B' ·) (deg (both y t T)) := by
  classical
  have secs {Ω} {_ : DecidableEq Ω} (φ : Ω' → Ω) {A : Ω → _} (a : ∀ ω, A ω ⊆ 𝓢.all) : ∀ p ∈ columnSet φ A, ∀ i, p.2 i ∈ 𝓢.sec p.1 := by
    rintro _ ⟨_, ⟨ω, rfl⟩, p, m, rfl⟩ i; dsimp only; split_ifs; exacts [a ω m, zero_mem _]
  have left {Ω} {_ : DecidableEq Ω} [Finite Ω] (φ : Ω' → Ω) {A : Ω → _} (a : ∀ ω, A ω ⊆ 𝓢.all) : spanOf (fun t : ℚ => M.X.geometry.Γ t)
      (ModuleRanks.push y Φ (both y t T) (columnSet φ A)) (second y (both y t T)) = (directSumIdeal 𝕐 (img y Φ t <| A ·) T).map (.funLeft _ _ φ) := by
    rw [show ModuleRanks.push y Φ (both y t T) (columnSet φ A) = columnSet φ (img y Φ t <| A ·) from ?_, spanOf_columnSet, show second y (both y t T) = T by cases y <;> rfl]
    · simp only [Rat.cast_sub]; rfl
    simp only [ModuleRanks.push, columnSet, img, Set.image_iUnion, Set.image_image]
    refine Set.iUnion_congr fun ω => Set.image_congr fun p m => congrArg _ (funext fun i => ?_)
    split_ifs; exacts [img_shift h (a ω m) .., h.isRep.zero ..]
  have right {Ω} {_ : DecidableEq Ω} [Finite Ω] (φ : Ω' → Ω) (A : Ω → Set (_ × (𝕊).R)) (D) :
      spanOf (fun D : ℚ × ℚ => (𝕊).Γ (D.1, D.2)) (columnSet φ A) D = (ideals 𝕊 (gens <| A ·) (deg D)).map (.funLeft _ _ φ) := by
    simp only [spanOf_columnSet, ideals, Space₂.ideal, iSup_image, Prod.map_fst, ← map_sub]; rfl
  have := h.len (a := both y t T) (Gen := columnSet id A') (Rel := columnSet φ A ∪ columnSet id B') (fun p m => m.elim (secs _ a' p) (·.elim (secs _ a p) (secs _ b p))) (by cases y <;> exact le)
  rwa [ModuleRanks.push.eq_1 _ _ _ (_ ∪ _), Set.image_union, ← ModuleRanks.push, ← ModuleRanks.push, spanOf_sup, spanOf_sup, left _ a, left _ a', left _ b, right, right, right,
    map_funLeft_id, map_funLeft_id, map_funLeft_id, map_funLeft_id] at this

theorem excess_idealInDegree_image (le : t ≤ τ) (a : A ⊆ 𝓢.all) (b : B ⊆ 𝓢.all) (T) :
    (𝕐).G (idealInDegree 𝕐 (img y Φ t A) T) (idealInDegree 𝕐 (img y Φ t B) T) = .ofReal (ν / M.X.tower.v) * (𝕊).space₂.excess (gens A) (gens B) (deg (both y t T)) := by
  have := gap_img h le (id : Unit → Unit) (fun _ => b) (fun _ => a) (fun _ => b) T
  rw [gap_id, map_funLeft_id, sup_idem, directSumIdeal, directSumIdeal, Gauge.pi] at this
  simpa only [Set.union_self, Fintype.sum_unique] using this

end

theorem conj_img {k : ℚ → (consts M.X.Lim)ˣ} {A} (e : Conjugates A (k <| first y ·) Φ Φ') :
    (∀ p ∈ img y Φ t A, od (k t).1.1 * p.2 ∈ rspan (img y Φ' t A) p.1) ∧ ∀ T, idealInDegree 𝕐 (img y Φ' t A) T = (idealInDegree 𝕐 (img y Φ t A) T).map ((𝕐).act (od (k t).1.1)) := by
  have const (c : consts M.X.Lim) : od c.1 ∈ consts M.X.Lim := let ⟨g, e⟩ := exists_move_eq odd c.1; Set.mem_of_eq_of_mem e (CField.smul_const g c.2)
  have eq (p) (m : p ∈ A) := e (a := both y t 0 - p.1) (b := both y t 0) (s := p.2) (by rwa [sub_sub_cancel])
  simp only [show first y (both y t 0) = t by cases y <;> rfl] at eq
  refine ⟨Set.forall_mem_image.2 fun p m => eq p m ▸ const_mem_rspan ⟨p, m, rfl⟩ (const _), fun T => ?_⟩
  rw [← idealInDegree_moved_mul]; simp only [idealInDegree, img, iSup_image]
  refine biSup_congr fun p m => ?_
  dsimp only [Prod.map, id]; rw [eq p m]
  exact ((𝕐).im_mul_unit _ (Units.map ((od.comp (consts M.X.Lim).subtype).codRestrict (consts M.X.Lim) const).toMonoidHom (k _)) _).symm

variable (Q mem) in
structure DirectImageDegrees where
  y : Bool
  ν : ℝ
  (τ t w : ℚ)
  𝓣 : Finset ℚ
  le : t ≤ τ
  nonempty : ∃ 𝓢 Φ, IsDirect Q mem y ν τ 𝓢 Φ

namespace DirectImageDegrees
variable (a : DirectImageDegrees Q mem)

abbrev c : ℝ≥0∞ := .ofReal (a.ν / M.X.tower.v)

abbrev D (T : ℚ) : ℝ × ℝ := deg (both a.y a.t T)

theorem exists_direct {A} (sub : A ⊆ (𝕊).graded.all) (count : A.Countable) : ∃ Φ 𝓢, IsDirect Q mem a.y a.ν a.τ 𝓢 Φ ∧ A ⊆ 𝓢.all := by
  obtain ⟨_, _, h⟩ := a.nonempty
  obtain ⟨Φ, h, -⟩ := h.extend sub count
  exact ⟨Φ, _, h, fun _ m => Graded.subset_closure (.inl (.inr m))⟩

abbrev At (Φ : Ω → ℚ × ℚ → ℚ × ℚ → (𝕊).R → M.X.Lim) (A B C : Ω → Set ((ℚ × ℚ) × (𝕊).R)) (r ε : ℝ≥0∞) : Prop :=
  Cert 𝕐 (fun ω => img a.y (Φ ω) a.t (A ω)) (fun ω => img a.y (Φ ω) a.t (B ω)) (fun ω => img a.y (Φ ω) a.t (C ω)) {a.w} a.𝓣 r ε

structure Holds (A B C : Ω → Set ((ℚ × ℚ) × (𝕊).R)) (r ε : ℝ≥0∞) : Prop where
  subset (ω : Ω) : A ω ∪ B ω ∪ C ω ⊆ (𝕊).graded.all
  countable (ω : Ω) : (A ω ∪ B ω ∪ C ω).Countable
  cert {Φ : Ω → ℚ × ℚ → ℚ × ℚ → (𝕊).R → M.X.Lim} : (∀ ω, ∃ 𝓢, IsDirect Q mem a.y a.ν a.τ 𝓢 (Φ ω) ∧ A ω ∪ B ω ∪ C ω ⊆ 𝓢.all) → a.At Φ A B C r ε

def NearlyGeneratedBy (𝔞 𝔟 𝔠 : Ω → Gens (𝕊).R) (r ε : ℝ≥0∞) : Prop := ∃ A B C, a.Holds A B C r ε ∧
  ∀ ω, (∀ D, (𝕊).space₂.excess (𝔞 ω) (gens (A ω)) (deg D) = 0) ∧ A ω ⊆ mult 𝕊 (𝔞 ω) ∧ B ω ⊆ mult 𝕊 (𝔟 ω) ∧ C ω ⊆ mult 𝕊 (𝔠 ω)

variable {a} [Fintype Ω] [Fintype Ω'] {A B C : Ω → Set ((ℚ × ℚ) × (Q.square mem).R)} {𝔞 𝔟 𝔠 : Ω → Gens (Q.square mem).R} {𝔞' 𝔟' 𝔠' : Ω' → Gens (Q.square mem).R}

theorem holds_of_each {𝓢 Φ : Ω → _} (h : ∀ ω, IsDirect Q mem a.y a.ν a.τ (𝓢 ω) (Φ ω)) (sub : ∀ ω, A ω ∪ B ω ∪ C ω ⊆ (𝓢 ω).all) (count : ∀ ω, (A ω ∪ B ω ∪ C ω).Countable)
    (cert : a.At Φ A B C r ε) : a.Holds A B C r ε := ⟨fun ω => (sub ω).trans (Graded.le_iff.1 (h ω).le), count, fun {Φ'} h' => by
  choose 𝓢' h' sub' using h'
  choose k e using fun ω => ((h ω).mono (Graded.closure_le.2 (sub ω))).unique ((h' ω).mono (Graded.closure_le.2 (sub' ω)))
  have conj (ω) {Z} (l : Z ⊆ A ω ∪ B ω ∪ C ω) := conj_img (t := a.t) (y := a.y) (k := k ω) (A := Z) (Φ := Φ ω) (Φ' := Φ' ω) fun _ _ _ m => e ω (Graded.subset_closure (l m))
  refine (cert.comp (η := 0) id (fun ω => od (k ω a.t).1.1) (fun ω => (conj ω fun _ m => .inl (.inr m)).1) (fun ω => (conj ω fun _ => .inr).1) fun T _ =>
    (Gauge.eq_zero _ (le_sup_of_le_left fun ξ m => ?_)).le).mono le_rfl le_rfl (zero_add _).le
  choose η m e using fun ω => ((conj ω fun _ m => .inl (.inl m)).2 T).le (m ω trivial)
  exact ⟨η, fun ω _ => m ω, funext e⟩⟩

theorem Holds.nearlyGeneratedBy_of_gap_le (h : a.Holds A B C r ε) (φ : Ω' → Ω) (sa : ∀ i, Spans 𝕊 (𝔞' i)) (sb : ∀ i, Spans 𝕊 (𝔟' i)) (b : ∀ i, B (φ i) ⊆ mult 𝕊 (𝔟' i))
    (c : ∀ i, C (φ i) ⊆ mult 𝕊 (𝔠' i)) (le : ∀ T ∈ a.𝓣, gap 𝕊 φ (gens <| A ·) 𝔞' 𝔟' (a.D T) ≤ η) : a.NearlyGeneratedBy 𝔞' 𝔟' 𝔠' r (a.c * η + ε) := by
  choose A' ma ca za using fun i => (sa i).exists_dense
  choose B' mb cb zb using fun i => (sb i).exists_dense
  have count (i) : (A' i ∪ (B' i ∪ B (φ i)) ∪ C (φ i)).Countable := by have := h.countable (φ i); simp only [Set.countable_union] at this ⊢; exact ⟨⟨ca i, cb i, this.1.2⟩, this.2⟩
  obtain ⟨Φ, 𝓢, direct, sub⟩ := a.exists_direct (Set.union_subset (Set.iUnion_subset h.subset) (Set.iUnion_subset fun i =>
    Set.union_subset ((ma i).trans (mult_subset (sa i).1)) ((mb i).trans (mult_subset (sb i).1)))) ((Set.countable_iUnion h.countable).union (Set.countable_iUnion fun i => (ca i).union (cb i)))
  rw [Set.union_subset_iff, Set.iUnion_subset_iff, Set.iUnion_subset_iff] at sub
  have cert := h.cert fun ω => ⟨_, direct, sub.1 ω⟩
  simp only [Set.union_subset_iff] at sub
  have sub' (i) := Set.union_subset (sub.2 i).2 (sub.1 (φ i)).1.2
  refine ⟨A', fun i => B' i ∪ B (φ i), (C <| φ ·), holds_of_each (fun _ => direct) (fun i => Set.union_subset (Set.union_subset (sub.2 i).1 (sub' i)) (sub.1 _).2) count <|
    cert.comp φ (fun _ => 1) (fun i p m => (one_mul p.2).symm ▸ mem_rspan (Set.image_mono Set.subset_union_right m)) (fun i p m => (one_mul p.2).symm ▸ mem_rspan m) fun T m => ?_,
    fun i => ⟨za i, ma i, Set.union_subset (mb i) (b i), c i⟩⟩
  rw [show (LinearMap.pi fun i => (𝕐).act 1 ∘ₗ .proj (φ i)) = .funLeft _ _ φ from LinearMap.ext fun _ => funext fun _ => one_smul M.X.Lim _,
    gap_img direct a.le φ (sub.1 · |>.1.1) (sub.2 · |>.1) sub']
  exact mul_le_mul_right ((gap_le (fun _ => Gauge.self ..) (fun i => excess_gens_eq_zero_of_subset_mult (ma i) _) fun i =>
    nonpos_iff_eq_zero.1 (((𝕊).space₂.excess_mono subset_rfl (Set.image_mono Set.subset_union_left)).trans (zb i _).le)).trans (le T m)) _

theorem NearlyGeneratedBy.refine (h : a.NearlyGeneratedBy 𝔞 𝔟 𝔠 r ε) (φ : Ω' → Ω) (sa : ∀ i, Spans 𝕊 (𝔞' i)) (sb : ∀ i, Spans 𝕊 (𝔟' i)) (b : ∀ i, 𝔟 (φ i) ⊆ 𝔟' i) (c : ∀ i, 𝔠 (φ i) ⊆ 𝔠' i)
    (le : ∀ T ∈ a.𝓣, gap 𝕊 φ 𝔞 𝔞' 𝔟' (a.D T) ≤ η) : a.NearlyGeneratedBy 𝔞' 𝔟' 𝔠' r (a.c * η + ε) :=
  let ⟨_, _, _, h, k⟩ := h
  h.nearlyGeneratedBy_of_gap_le φ sa sb (fun i => (k _).2.2.1.trans (mult_mono (b i))) (fun i => (k _).2.2.2.trans (mult_mono (c i))) fun T m =>
    (gap_le (fun ω => (k ω).1 _) (fun _ => Gauge.self ..) fun _ => Gauge.self ..).trans (le T m)

omit [Fintype Ω] in
theorem NearlyGeneratedBy.mono : a.NearlyGeneratedBy 𝔞 𝔟 𝔠 r ε → r ≤ r' → ε ≤ ε' → a.NearlyGeneratedBy 𝔞 𝔟 𝔠 r' ε' :=
  fun ⟨A, B, C, h, k⟩ x y => ⟨A, B, C, ⟨h.1, h.2, fun m => (h.3 m).mono le_rfl x y⟩, k⟩

theorem NearlyGeneratedBy.pi {I : Type} [Fintype I] {𝔞 𝔟 𝔠 : I → Ω → Gens (𝕊).R} (h : ∀ i, a.NearlyGeneratedBy (𝔞 i) (𝔟 i) (𝔠 i) r ε) (e : Ω' ≃ Ω × I) :
    a.NearlyGeneratedBy (fun x => 𝔞 (e x).2 (e x).1) (fun x => 𝔟 (e x).2 (e x).1) (fun x => 𝔠 (e x).2 (e x).1) (Fintype.card I * r) (Fintype.card I * ε) := by
  choose A B C h k using h
  refine ⟨fun x => A (e x).2 (e x).1, fun x => B (e x).2 (e x).1, fun x => C (e x).2 (e x).1, ⟨fun _ => (h _).1 _, fun _ => (h _).2 _, fun {Φ} m => ?_⟩, fun _ => k _ _⟩
  simpa only [DirectImageDegrees.At, Prod.mk.eta, Equiv.symm_apply_apply] using
    (Cert.pi fun i => (h i).cert (Φ := fun ω => Φ (e.symm (ω, i))) fun ω => by simpa only [Equiv.apply_symm_apply] using m (e.symm (ω, i))).equiv e

end DirectImageDegrees

def DirectImageDegrees.CopiesNearlyGenerated [Fintype Ω] (a : DirectImageDegrees Q mem) (X 𝔟 𝔪 : Ω → Gens (𝕊).R) (N : ℕ) (r ε : ℝ≥0∞) : Prop := ∃ (N₀ k : ℕ) (F : Ω × Fin (k + 1) → Gens (𝕊).R) (r₀ ε₀ : ℝ≥0∞),
  N = N₀ * (k + 1) ∧ a.NearlyGeneratedBy F (𝔟 ·.1) (𝔪 ·.1) r₀ ε₀ ∧ N₀ * r₀ ≤ r ∧ ∀ T ∈ a.𝓣, N₀ * (a.c * ∑ x, (𝕊).space₂.excess (X x.1) (F x ∪ 𝔟 x.1) (a.D T) + ε₀) ≤ ε

variable (Q mem) in
@[irreducible] def turn : 𝔾 × 𝔾 →* RingAut (𝕊).R := Q.translate (.id 𝔾)

theorem turn_eq (g) (f : (𝕊).R) : turn Q mem g f = UltraPower.map late (Q.hom g) f := by unfold turn; exact Q.translate_eq _ g f

theorem turn_respects (g) : (𝕊).space₂.Respects ⊥ (turn Q mem g) := by unfold turn; exact (Q.keeps_translate mem _ g).toRespects

theorem turn_mem (g) {D} {f : (𝕊).R} (m : f ∈ (𝕊).sec D) : turn Q mem g f ∈ (𝕊).sec D := respects_mem (turn_respects g) m

theorem turn_copy (g) (c : Laurent.Sym) (f : (𝕊).R) : turn Q mem g (c • f) = c • turn Q mem g f := by
  rw [turn_eq, turn_eq]; exact map_smul (UltraPower.map late (Q.hom g)) c f

theorem turn_mult (g) {A} {𝔞 : Gens (𝕊).R} (h : A ⊆ mult 𝕊 𝔞) : moved (turn Q mem g) A ⊆ mult 𝕊 (𝔞.map (turn Q mem g)) := Set.image_subset_iff.2 fun f m => by
  obtain ⟨l, p, m, s, k, e⟩ := h m
  refine ⟨l.of fun c e => (turn_copy g c f.2).symm.trans (congrArg (turn Q mem g) e), (p.1, turn Q mem g p.2), Set.mem_image_of_mem _ m, turn Q mem g s, turn_mem g k, ?_⟩
  simp only [Prod.map_snd, ← e, map_mul]

theorem DirectImageDegrees.NearlyGeneratedBy.turn [Fintype Ω] {a : DirectImageDegrees Q mem} {𝔞 𝔟 𝔠 : Ω → Gens (𝕊).R} (h : a.NearlyGeneratedBy 𝔞 𝔟 𝔠 r ε) (sa : ∀ ω, 𝔞 ω ⊆ all (𝕊).sec) (c : Ω → 𝔾 × 𝔾)
    {g : 𝔾} (same : ∀ ω, cond a.y (c ω).2 (c ω).1 = g) :
    a.NearlyGeneratedBy (fun ω => (𝔞 ω).map (turn Q mem (c ω))) (fun ω => (𝔟 ω).map (turn Q mem (c ω))) (fun ω => (𝔠 ω).map (turn Q mem (c ω))) r ε := by
  obtain ⟨A, B, C, h, k⟩ := h
  refine ⟨fun ω => moved (Layer.turn Q mem (c ω)) (A ω), fun ω => moved (Layer.turn Q mem (c ω)) (B ω), fun ω => moved (Layer.turn Q mem (c ω)) (C ω),
    ⟨fun ω => ?_, fun ω => ?_, fun {Φ} direct => ?_⟩, fun ω => ⟨fun D => ?_, turn_mult _ (k ω).2.1, turn_mult _ (k ω).2.2.1, turn_mult _ (k ω).2.2.2⟩⟩
  · simp only [← Set.image_union]; exact Set.image_subset_iff.2 fun p m => turn_mem (D := deg p.1) (f := p.2) (c ω) (h.1 ω m)
  · simp only [← Set.image_union]; exact (h.2 ω).image _
  · choose 𝓢 direct sub using direct
    simp only [← Set.image_union, Set.image_subset_iff] at sub
    have back (ω) : IsDirect Q mem a.y a.ν a.τ (.closure (A ω ∪ B ω ∪ C ω)) fun D E f => (fun _ : ℕ => g)⁻¹ • Φ ω D E (Layer.turn Q mem (c ω) f) := by
      refine (direct ω).map (fun _ => (c ω)⁻¹) (Graded.closure_le.2 (h.1 ω)) fun D E f m => ⟨Layer.turn Q mem (c ω) f,
        (Graded.mem_of_le ((Graded.closure_le (𝓡 := (𝓢 ω).comap (.id _) (Layer.turn Q mem (c ω)).toRingHom)).2 (sub ω)) m :), ?_, ?_⟩
      · exact (termwise_const ..).trans ((turn_eq ..).symm.trans (by rw [map_inv]; exact RingEquiv.symm_apply_apply ..))
      · rw [show cond a.y (c ω)⁻¹.2 (c ω)⁻¹.1 = g⁻¹ by rw [← same ω]; cases a.y <;> rfl]; rfl
    have := Cert.smul (M.X.symmetric 𝔾).1 (M.X.symmetric 𝔾).2 (h.cert fun ω => ⟨_, back ω, Graded.subset_closure⟩) (fun _ : ℕ => g) fun ω => by
      simp only [img, ← Set.image_union]; exact img_mem (back ω) Graded.subset_closure
    simpa only [DirectImageDegrees.At, img, moved, Set.image_image, Prod.map, smul_inv_smul, id] using this
  · have secs := gens_subset fun _ m => h.1 ω (.inl (.inl m))
    rw [show gens (moved (Layer.turn Q mem (c ω)) (A ω)) = (gens (A ω)).map (Layer.turn Q mem (c ω)) by simp only [Gens.map, Set.image_image]; rfl]
    exact ((turn_respects _).excess (sa ω) secs _).trans ((k ω).1 D)

end FormsAsCovers.Blur.ModuleRanks.Layer
