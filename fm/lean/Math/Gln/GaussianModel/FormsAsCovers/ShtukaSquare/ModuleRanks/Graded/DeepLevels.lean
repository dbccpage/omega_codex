import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.Kleiman

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Layer
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand Diagonal Image Steady Square
open QuaternionForms hiding red ulim
open Grand.Variety (ev od late)
open GaussianFoundations.TestsBoundedBy (even odd)
open Gens (all)
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground termwise termwise_const)
open scoped ENNReal NNReal FormsAsCovers.Blur.True
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {Ω J H ℒ : Type} [Group H] [Fintype Ω] [Fintype J] [Preorder ℒ]

theorem sum_iSup_le {α : J → Type} [∀ j, Nonempty (α j)] {f : ∀ j, α j → ℝ≥0∞} {δ} (h : ∀ x : ∀ j, α j, ∑ j, f j (x j) ≤ δ) : ∑ j, ⨆ x, f j x ≤ δ := by
  classical
  simp only [← fun j => (Function.surjective_eval (β := α) j).iSup_comp (f j)]
  rw [ENNReal.finsetSum_iSup fun x y => ⟨fun j => if f j (x j) ≤ f j (y j) then y j else x j, fun j => by dsimp [Function.eval]; split_ifs with l; exacts [⟨l, le_rfl⟩, ⟨le_rfl, le_of_not_ge l⟩]⟩]
  exact iSup_le h

structure Often (P : ∀ (I : Type) [Fintype I], (I → H) → Prop) : Prop where
  find (I : Type) [Fintype I] [Nonempty I] (g : I → H) : ∃ (I' : Type) (_ : Fintype I') (_ : Nonempty I') (g' : I' → H), P (I' × I) fun x => g' x.1 * g x.2
  keep {I : Type} [Fintype I] {g : I → H} (I' : Type) [Fintype I'] (g' : I' → H) : P I g → P (I' × I) fun x => g' x.1 * g x.2

theorem Often.exists {P : Ω → ∀ (I : Type) [Fintype I], (I → H) → Prop} (h : ∀ ω, Often (P ω)) : ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (g : I → H), ∀ ω, P ω I g := by
  classical
  suffices ∀ s : Finset Ω, ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (g : I → H), ∀ ω ∈ s, P ω I g by simpa only [Finset.mem_univ, true_imp_iff] using this .univ
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨Unit, inferInstance, inferInstance, 1, by simp⟩
  | insert ω s _ k =>
    obtain ⟨I, _, _, g, k⟩ := k
    obtain ⟨I', _, _, g', new⟩ := (h ω).find I g
    exact ⟨I' × I, inferInstance, inferInstance, _, (Finset.forall_mem_insert ..).2 ⟨new, fun ω m => (h ω).keep I' g' (k ω m)⟩⟩

section
variable {S : Square L n} {D : ℝ × ℝ}

theorem gap_fst {K : Type} [Fintype K] {𝔞 𝔟 : Ω → Gens S.R} {𝔞' 𝔟' 𝔫' : Ω × K → Gens S.R} (b : ∀ x, 𝔟 x.1 ⊆ 𝔟' x) (c : ∀ x, 𝔫' x ⊆ 𝔟' x) :
    gap S Prod.fst 𝔞 𝔞' 𝔟' D ≤ ∑ ω, S.space₂.gap (𝔟 ω ∪ 𝔞 ω) (fun k => 𝔟' (ω, k) ∪ 𝔞' (ω, k)) (fun k => 𝔫' (ω, k)) D := by
  refine le_trans (S.G.mono ?_ ?_) ((S.G.map_le (LinearEquiv.curry S.Λ S.Amb Ω K).symm.toLinearMap ..).trans (S.G.pi ..).le)
  · exact fun ξ m => ⟨ξ.curry, fun ω _ k _ => S.space₂.ideal_mono Set.subset_union_right (m (ω, k) trivial), rfl⟩
  rintro _ ⟨ξ, m, rfl⟩
  have this (ω) : ∃ x ∈ S.space₂.ideal S.Γ (𝔞 ω) D, ∀ k, ξ ω k - x ∈ S.space₂.ideal S.Γ (𝔟' (ω, k)) D := by
    obtain ⟨_, ⟨_, both, rfl⟩, z, mz, e⟩ := Submodule.mem_sup.1 (m ω trivial)
    obtain ⟨y, my, x, mx, rfl⟩ := Submodule.mem_sup.1 (S.space₂.ideal_union.le both)
    exact ⟨x, mx, fun k => by convert add_mem (S.space₂.ideal_mono (b (ω, k)) my) (S.space₂.ideal_mono (c _) (mz k trivial)) using 1; rw [← e]; dsimp; abel⟩
  choose x mx rest using this
  exact Submodule.mem_sup.2 ⟨_, ⟨x, fun ω _ => mx ω, rfl⟩, fun p => ξ p.1 p.2 - x p.1, fun p _ => rest p.1 p.2, funext fun _ => add_sub_cancel ..⟩

variable (index : ℒ → ℕ) (𝔫 : ℒ → Gens S.R) (𝔪 : J → Gens S.R) (Rel 𝒦 : J → ℒ → Gens S.R) (𝓓 : Finset (ℝ × ℝ))

def spannedLength (l : ℒ) (F : J → Gens S.R) : ℝ≥0∞ := ∑ D ∈ 𝓓, ∑ j, S.space₂.excess (Rel j l ∪ (𝔪 j).mul (F j)) (𝔫 l) D

def MultipliersCardLe (k : ℕ) (l : ℒ) (F : J → Gens S.R) : Prop := ∀ j, F j ⊆ 𝒦 j l ∧ (F j).encard ≤ k

variable {index 𝔫 𝔪 Rel 𝒦 𝓓} {F F' : J → Gens S.R} {l : ℒ} {k : ℕ}

omit [Fintype J] [Preorder ℒ] in
theorem MultipliersCardLe.union (h : MultipliersCardLe 𝒦 k l F) (h' : MultipliersCardLe 𝒦 k l F') : MultipliersCardLe 𝒦 (k + k) l fun j => F j ∪ F' j := fun j =>
  ⟨Set.union_subset (h j).1 (h' j).1, (Set.encard_union_le ..).trans (add_le_add (h j).2 (h' j).2)⟩

omit [Preorder ℒ] in
theorem worth_union_eq_add_sum_excess (sub : ∀ j, 𝔫 l ⊆ Rel j l) : spannedLength 𝔫 𝔪 Rel 𝓓 l (fun j => F j ∪ F' j) =
    spannedLength 𝔫 𝔪 Rel 𝓓 l F + ∑ D ∈ 𝓓, ∑ j, S.space₂.excess ((𝔪 j).mul (F' j)) ((𝔪 j).mul (F j) ∪ Rel j l) D := by
  simp only [spannedLength, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Gens.mul, Set.image2_union_right, ← Set.union_assoc, S.space₂.excess_union, Set.union_eq_left.2 ((sub j).trans Set.subset_union_left), Set.union_comm _ (Rel j l)]; rfl

omit [Preorder ℒ] in
theorem exists_most [Nonempty ℒ] (secs : ∀ j l, 𝒦 j l ⊆ all S.sec) {N : ℕ} (ν : ℕ) {δ : ℝ≥0} (pos : 0 < δ) {B : ℝ≥0}
    (fin : ∀ k l F, MultipliersCardLe 𝒦 k l F → index l * spannedLength 𝔫 𝔪 Rel 𝓓 l F ≤ B) (total : ∀ l, index l * ∑ D ∈ 𝓓, ∑ j, S.space₂.excess (𝔪 j) (Rel j l) D ≤ (N + 1) * δ) :
    ∃ k ∈ Set.Icc ν (2 ^ N * ν), ∃ l F, MultipliersCardLe 𝒦 k l F ∧ ∀ l' F', MultipliersCardLe 𝒦 (k + k) l' F' → index l' * spannedLength 𝔫 𝔪 Rel 𝓓 l' F' ≤ index l * spannedLength 𝔫 𝔪 Rel 𝓓 l F + (δ + δ) := by
  let P (k : ℕ) := {x : ℒ × (J → Gens S.R) // MultipliersCardLe 𝒦 k x.1 x.2}
  let ℓ (k) := ⨆ x : P k, index x.1.1 * spannedLength 𝔫 𝔪 Rel 𝓓 x.1.1 x.1.2
  have sup {k} (x : P k) := le_iSup (fun x : P k => index x.1.1 * spannedLength 𝔫 𝔪 Rel 𝓓 x.1.1 x.1.2) x
  obtain ⟨k, le, step⟩ := Levels.exists_step_le (ℓ := fun k => ℓ (2 ^ k * ν)) (n := N) (δ := δ) <| iSup_le fun x => by
    refine le_trans ?_ (add_le_add (sup ⟨(x.1.1, fun _ => ∅), by simp [MultipliersCardLe]⟩) (total x.1.1))
    simp only [spannedLength, ← mul_add, ← Finset.sum_add_distrib, Space₂.excess, S.space₂.ideal_union]
    refine mul_le_mul_right (Finset.sum_le_sum fun D _ => Finset.sum_le_sum fun j _ => ?_) _
    exact (S.G.sup_left ..).trans_le (add_le_add (S.G.mono_left le_sup_left) (S.G.mono (S.space₂.isSub_Γ.ideal_mul_le ((x.2 j).1.trans (secs ..))) le_sup_left))
  rw [pow_succ', mul_assoc, two_mul] at step
  have : Nonempty (P (2 ^ k * ν)) := ⟨(Classical.arbitrary _, fun _ => ∅), by simp [MultipliersCardLe]⟩
  obtain ⟨x, near⟩ := lt_iSup_iff.1 ((ENNReal.lt_add_right (a := ℓ (2 ^ k * ν)) (ne_top_of_le_ne_top ENNReal.coe_ne_top (iSup_le fun x => fin _ _ _ x.2))
    (ENNReal.coe_pos.2 pos).ne').trans_eq (ENNReal.iSup_add _))
  exact ⟨_, ⟨Nat.le_mul_of_pos_left _ (by positivity), by gcongr⟩, _, _, x.2, fun l F f =>
    (sup ⟨(l, F), f⟩).trans (step.trans ((add_le_add_left near.le _).trans (add_assoc ..).le))⟩

end

variable {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)} {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V}
  {A₀ : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} {Q : HodgeSquare M} [NeZero (2 * frank n - 2)] {γ : ℕ → V}
  {mem : ∀ i, (γ i).1 ∈ thetas n}
local notation "𝕊" => Q.square mem
local notation "𝕐" => M.X.geometry.toSpace
set_option maxHeartbeats 1600000

theorem gap_turn {K : Type} [Fintype K] (g) {𝔞 : Gens (𝕊).R} {A C : K → Gens (𝕊).R} (a : 𝔞 ⊆ all (𝕊).sec) (b : ∀ i, A i ⊆ all (𝕊).sec) (c : ∀ i, C i ⊆ all (𝕊).sec) (D) :
    (𝕊).space₂.gap (𝔞.map (turn Q mem g)) (fun i => (A i).map (turn Q mem g)) (fun i => (C i).map (turn Q mem g)) D ≤ (𝕊).space₂.gap 𝔞 A C D := by
  have below : ((𝕊).space₂.twist _ (turn_respects g).mem).Below (𝕊).space₂ 1 := fun Ω _ Gen Rel D a b => by
    have := (turn_respects g).keeps.span (algebra Q mem) D a b
    simp only [spanOf, mapColumns, iSup_image] at this
    exact this.le.trans (one_mul _).ge
  refine le_of_eq_of_le ?_ ((below.gap a b c D).trans (one_mul _).le)
  simp only [Space₂.gap, Space₂.ideal, Gens.map, iSup_image]; rfl

variable {𝔎 : Type} [Group 𝔎] [OrderBot ℒ] {𝓒 : Cells n 𝔎 ℒ} (act : 𝓒.Action (Q.square mem) H) {ι : H →* 𝔾} (same : ∀ g, act.act g = turn Q mem (ι g.1, ι g.2)) {C C₀ : ℝ}
  (hom : letI := Formula.sequences M ι; M.X.geometry.Uniform (ℕ → H) C) (a : DirectImageDegrees Q mem) {w₀ T₀ : ℚ} (pw : 0 ≤ w₀) (lt : w₀ < a.w) (lt₀ : a.w < T₀)
  (room : ∀ T ∈ a.𝓣, a.w < T ∧ C * (T₀ - a.w) < T - a.w) {r : ℝ} (pr : 0 < r) {ε : ℝ≥0∞} (pε : 0 < ε)
include same hom pw lt lt₀ room pε

include pr in
theorem often {𝔞 𝔟 𝔠 : Ω → Gens (𝕊).R} {e : Ω → ℝ≥0∞} (h : ∀ ω, a.IsTight w₀ (𝔞 ω) (𝔟 ω) (𝔠 ω) (e ω))
    (count : ∑ ω, (𝕊).space₂.excess (𝔞 ω) (𝔟 ω) (a.D T₀) ≤ .ofReal (r * (T₀ - a.w) ^ (𝕊).d)) :
    Often fun I _ g => let F (𝔞 : Ω → Gens (𝕊).R) (x : I × Ω) := (𝔞 x.2).map (act.act (g x.1, g x.1))
      a.NearlyGeneratedBy (F 𝔞) (F 𝔟) (F 𝔠) (Fintype.card I * .ofReal (r * a.ν / (𝕊).vol)) (Fintype.card I * (a.c * ∑ ω, e ω + ε)) := by
  refine ⟨fun I _ _ g => ?_, fun {I _ g} I' _ g' cheap => ?_⟩
  · obtain ⟨I', _, _, g', cheap⟩ := a.kleiman ι hom pw lt lt₀ room (fun x : I × Ω => (h x.2).turn (ι (g x.1), ι (g x.1))) (r := Fintype.card I * r) (by positivity) (by
      simp only [fun g ω => (turn_respects (Q := Q) (mem := mem) g).excess (h ω).subset (h ω).rel.subset, Fintype.sum_prod_type]
      rw [mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_right count _)
      (ε := Fintype.card I * ε) (ENNReal.mul_pos (by simp) pε.ne')
    have := DirectImageDegrees.NearlyGeneratedBy.pi (I := Unit) (fun _ => cheap) ((Equiv.prodAssoc ..).trans (Equiv.prodPUnit _).symm)
    simp only [Gens.map_map, ← map_mul, Prod.mk_mul_mk] at this
    simp only [same]
    refine ⟨I', ‹_›, ‹_›, g', this.mono (le_of_eq ?_) (le_of_eq ?_)⟩
    · rw [mul_assoc, mul_div_assoc, ENNReal.ofReal_mul (by positivity)]; simp [mul_assoc]
    · simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_unit]; push_cast; ring
  · have := DirectImageDegrees.NearlyGeneratedBy.pi (fun i => cheap.turn (fun _ => (act.respects _).subset (h _).subset) (fun _ => (ι (g' i), ι (g' i))) fun _ => Bool.cond_self ..)
      ((Equiv.prodAssoc ..).trans (.prodComm ..))
    simp only [same, Gens.map_map, ← map_mul, Prod.mk_mul_mk, Fintype.card_prod, Nat.cast_mul, mul_assoc] at this ⊢
    exact this

variable (pure : (Q.square mem).IsPure) (small : 𝓒.IsSmall (Q.square mem) C₀) {𝔪 : J → Gens (Q.square mem).R} {Rel 𝒦 : J → ℒ → Gens (Q.square mem).R}

omit same hom pw lt lt₀ room pε in
variable (w₀) in
structure IsLayer (𝔪 : Gens (𝕊).R) (Rel 𝒦 : ℒ → Gens (𝕊).R) : Prop where
  gen : act.levels.IsLocal fun _ => 𝔪
  rel : act.levels.IsLocal Rel
  mul : act.levels.IsLocal 𝒦
  sub (l : ℒ) : (𝕊).rels (𝓒.set l) ⊆ Rel l
  top : IsSolid 𝔪
  steady : Stays 𝔪
  solid (l : ℒ) : IsSolid (Rel l)
  stays (l : ℒ) : Stays (𝒦 l)
  off (l : ℒ) : ∀ p ∈ 𝔪.mul (𝒦 l), Lies (Set.range spare)ᶜ p.2 ∧ cond a.y p.1.2 p.1.1 ≤ w₀

include pr pure small in
theorem exists_translates_at_deep_levels (h : ∀ j, IsLayer act a w₀ (𝔪 j) (Rel j) (𝒦 j)) {N ν : ℕ} {δ : ℝ≥0} (pos : 0 < δ)
    (total : ∀ l, 𝓒.index l * ∑ D ∈ a.𝓣.image a.D, ∑ j, (𝕊).space₂.excess (𝔪 j) (Rel j l) D ≤ (N + 1) * δ)
    {l₁ : ℒ} (count : ∀ l ≥ l₁, ∀ F, MultipliersCardLe 𝒦 (2 ^ N * ν) l F → 𝓒.index l * ∑ j, (𝕊).space₂.excess ((𝔪 j).mul (F j)) (Rel j l) (a.D T₀) ≤ .ofReal (r * (T₀ - a.w) ^ (𝕊).d)) :
    ∃ P, Often (H := H) P ∧ ∃ l₀, ∀ (I : Type) [Fintype I] [Nonempty I] g, P I g → ∀ (c₀ : H × H) (l : I → ℒ) (k) (X : I → J → Gens (𝕊).R), (∀ i, l₀ ≤ l i ∧ 𝓒.index (l i) = k) →
      (∀ i j, X i j ⊆ all (𝕊).sec ∧ ∀ F ⊆ 𝒦 j (l i), F.Finite → ∃ b ⊆ 𝒦 j (l i), b.encard ≤ ν ∧
        ∀ D, (𝕊).space₂.excess (X i j) ((𝔪 j).mul F ∪ Rel j (l i)) D ≤ (𝕊).space₂.excess ((𝔪 j).mul b) ((𝔪 j).mul F ∪ Rel j (l i)) D) →
      let F (𝔞 : I → J → Gens (𝕊).R) (x : I × J) := (𝔞 x.1 x.2).map (act.act (c₀ * (g x.1, g x.1)))
      a.CopiesNearlyGenerated (F X) (F fun i j => Rel j (l i)) (F fun _ => 𝔪) k (Fintype.card I * .ofReal (r * a.ν / (𝕊).vol)) (Fintype.card I * (6 * a.c * δ + ε)) := by
  let 𝔫 (l) := (𝕊).rels (𝓒.set l)
  have secs {k l F} (f : MultipliersCardLe 𝒦 k l F) (j) : (𝔪 j).mul (F j) ⊆ all (𝕊).sec := Gens.mul_subset (𝕊).mul_mem (h j).top.subset ((f j).1.trans ((h j).mul.subset l))
  have secs' {k l F} (f : MultipliersCardLe 𝒦 k l F) (j) := Set.union_subset ((h j).rel.subset l) (secs f j)
  choose B bound using fun D => (act.isRing pure small D).finite
  obtain ⟨k, ⟨many, few⟩, ⟨l₀, late₀⟩, F, f, most⟩ := exists_most (ℒ := Set.Ici l₁) (index := (𝓒.index ·.1)) (𝔫 := (𝔫 ·.1)) (𝔪 := 𝔪) (Rel := (Rel · ·.1)) (𝒦 := (𝒦 · ·.1))
      (𝓓 := a.𝓣.image a.D) (fun j l => (h j).mul.subset l) ν pos (B := ∑ D ∈ a.𝓣.image a.D, ∑ _ : J, B D) (fun k l F (f : MultipliersCardLe 𝒦 k l F) => by
    simp only [spannedLength, Finset.mul_sum, ENNReal.ofNNReal_finsetSum]
    exact Finset.sum_le_sum fun D _ => Finset.sum_le_sum fun j _ => (mul_le_mul_right ((𝕊).G.mono_left ((𝕊).space₂.isSub_Γ.ideal_le (secs' f j))) _).trans (bound D l)) (total ·.1)
  replace f : MultipliersCardLe 𝒦 k l₀ F := f
  replace most (l) (le : l₀ ≤ l) (F') (f : MultipliersCardLe 𝒦 (k + k) l F') : 𝓒.index l * spannedLength 𝔫 𝔪 Rel (a.𝓣.image a.D) l F' ≤ 𝓒.index l₀ * spannedLength 𝔫 𝔪 Rel (a.𝓣.image a.D) l₀ F + (δ + δ) :=
    most ⟨l, le_trans late₀ le⟩ F' f
  have pl : 0 < 𝓒.index l₀ := by obtain ⟨k, _, e, -⟩ := 𝓒.cosets (bot_le (a := l₀)); simp [e, 𝓒.index_bot]
  have cancel {x : ℝ≥0∞} (le : 𝓒.index l₀ * (spannedLength 𝔫 𝔪 Rel (a.𝓣.image a.D) l₀ F + x) ≤ 𝓒.index l₀ * spannedLength 𝔫 𝔪 Rel (a.𝓣.image a.D) l₀ F + (δ + δ)) : 𝓒.index l₀ * x ≤ δ + δ :=
    ENNReal.le_of_add_le_add_left (ENNReal.mul_ne_top (by simp) (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.sum_ne_top.2 fun j _ =>
      (𝕊).space₂.len_ne_top ((𝕊).space₂.isSub_Γ.ideal_le (secs' f j)))) ((mul_add ..).ge.trans le)
  let Z (j) := {F // F ⊆ 𝒦 j l₀ ∧ F.encard ≤ k}
  have : ∀ j, Nonempty (Z j) := fun j => ⟨_, f j⟩
  let e (j) := ⨆ b : Z j, ∑ D ∈ a.𝓣.image a.D, (𝕊).space₂.excess ((𝔪 j).mul b.1) ((𝔪 j).mul (F j) ∪ Rel j l₀) D
  have drift : 𝓒.index l₀ * ∑ j, e j ≤ δ + δ := by
    rw [Finset.mul_sum]; simp only [e, ENNReal.mul_iSup]
    refine sum_iSup_le fun b => ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    exact cancel (worth_union_eq_add_sum_excess (𝔫 := 𝔫) (h · |>.sub l₀) ▸ most l₀ le_rfl _ (f.union fun j => (b j).2))
  have off {k l F} (f : MultipliersCardLe 𝒦 k l F) (j p) (m : p ∈ (𝔪 j).mul (F j)) := (h j).off l p (Gens.mul_mono subset_rfl (f j).1 m)
  have tight (j) : a.IsTight w₀ ((𝔪 j).mul (F j)) (Rel j l₀) (𝔪 j) (e j) := by
    refine ⟨secs f j, (off f j · · |>.1), (off f j · · |>.2), mult_mul ((f j).1.trans ((h j).mul.subset _)), (h j).solid _, (h j).top, fun A sub count => ?_⟩
    filter_upwards [(Set.finite_of_encard_le_coe (f j).2).eventually_all.2 fun p m => (h j).stays l₀ p ((f j).1 m),
      fastSubsequence_mult sub count (𝔟 := fun i => (𝔪 j).mul ((fun p => (p.1, speed i p.1 p.2)) '' F j)) (Set.forall_mem_image2.2 fun p x q y =>
        (((h j).steady p x).and (speed_mul p.1 q.1 p.2 q.2)).mono fun i k => ⟨_, k.1, (q.1, speed i q.1 q.2), ⟨q, y, rfl⟩, congrArg (Prod.mk (p.1 + q.1)) k.2.symm⟩)] with i inside zero D m
    refine (excess_le_of_left_eq_zero (zero D)).trans (le_iSup_of_le (α := ℝ≥0∞) (ι := Z j) ⟨(fun p : (ℝ × ℝ) × (𝕊).R => (p.1, speed i p.1 p.2)) '' F j,
      Set.image_subset_iff.2 inside, (Set.encard_image_le ..).trans (f j).2⟩ ?_)
    exact Finset.single_le_sum (f := fun D => (𝕊).space₂.excess _ _ D) (fun _ _ => zero_le) (by rwa [← Finset.coe_image] at m)
  refine ⟨_, often act same hom a pw lt lt₀ room (r := r / 𝓒.index l₀) (by positivity) (ENNReal.div_pos pε.ne' (b := 𝓒.index l₀) (by simp)) tight (by
    rw [div_mul_eq_mul_div, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.le_div_iff_mul_le (by simp [pl.ne']) (by simp), mul_comm]
    exact count l₀ late₀ F fun j => ⟨(f j).1, (f j).2.trans (Nat.cast_le.2 few)⟩), l₀, fun I _ _ g cheap c₀ l k' X deep like => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k' = 𝓒.index l₀ * (m + 1) := let ⟨m, _, e, _⟩ := 𝓒.cosets (deep (Classical.arbitrary I)).1; ⟨m, (deep _).2.symm.trans e⟩
  have pieces (i) : ∃ c : Fin (m + 1) → act.levels.cell l₀, ∀ D,
      (𝕊).G (⨅ κ, (𝕊).space₂.ideal (𝕊).Γ ((𝔫 (l i)).map (act.act (onSide a.y (c κ).1))) D) ((𝕊).space₂.ideal (𝕊).Γ (𝔫 l₀) D) = 0 := by
    obtain ⟨m', c, index, cover, d⟩ := act.exists_pieces (deep i).1 a.y
    obtain rfl := Nat.succ_injective (Nat.eq_of_mul_eq_mul_left pl (index.symm.trans (deep i).2))
    obtain ⟨_, -, _, _, p⟩ := small.partition cover d
    exact ⟨c, fun D => by simpa only [← act.map_rels] using p.inf_eq_zero pure D⟩
  choose c inj using pieces
  let φ (i κ) := act.act (onSide a.y (c i κ).1)
  let F' (i κ j) := (F j).map (φ i κ)⁻¹
  have f' (i κ) : MultipliersCardLe 𝒦 k (l i) (F' i κ) := fun j => ⟨(Gens.map_mono (f j).1).trans ((h j).mul.back (deep i).1 a.y (c i κ)), (Set.encard_image_le ..).trans (f j).2⟩
  choose b sub card le using fun i κ j => (like i j).2 _ (f' i κ j).1 (Set.finite_of_encard_le_coe (f' i κ j).2)
  have up₁ (i κ j) : Rel j l₀ ⊆ (Rel j (l i)).map (φ i κ) := Gens.subset_map ((h j).rel.back (deep i).1 a.y (c i κ))
  have up₂ (i κ j) : 𝔪 j ⊆ (𝔪 j).map (φ i κ) := Gens.subset_map ((h j).gen.back (deep i).1 a.y (c i κ))
  have up (i κ j) : Rel j l₀ ∪ (𝔪 j).mul (F j) ⊆ (Rel j (l i) ∪ (𝔪 j).mul (F' i κ j) : Gens _).map (φ i κ) := Gens.subset_map <| by
    rw [Gens.map_union, Gens.map_mul]; exact Set.union_subset_union ((h j).rel.back (deep i).1 a.y (c i κ)) (Gens.mul_mono ((h j).gen.back (deep i).1 a.y (c i κ)) subset_rfl)
  let Δ (i j D) := (𝕊).space₂.gap (Rel j l₀ ∪ (𝔪 j).mul (F j)) (fun κ => (Rel j (l i) ∪ (𝔪 j).mul (F' i κ j) : Gens _).map (φ i κ)) (fun κ => (𝔫 (l i)).map (φ i κ)) D
  let Δ' (i κ j D) := (𝕊).space₂.excess ((𝔪 j).mul (b i κ j)) ((𝔪 j).mul (F' i κ j) ∪ Rel j (l i)) D
  have key (i T) (mT : T ∈ a.𝓣) : 𝓒.index l₀ * (∑ j, Δ i j (a.D T) + ∑ κ, ∑ j, Δ' i κ j (a.D T)) ≤ δ + δ := by
    refine (mul_le_mul_right (Finset.single_le_sum (f := fun D => ∑ j, Δ i j D + ∑ κ, ∑ j, Δ' i κ j D) (fun _ _ => zero_le) (Finset.mem_image_of_mem a.D mT)) _).trans (cancel ?_)
    have := Finset.sum_le_card_nsmul .univ _ _ fun κ _ => most (l i) (deep i).1 _ ((f' i κ).union (F' := b i κ) fun j => ⟨sub .., (card ..).trans (Nat.cast_le.2 many)⟩)
    rw [← Finset.mul_sum, (deep i).2, Finset.card_fin, nsmul_eq_mul, Nat.cast_mul, mul_comm (𝓒.index l₀ : ℝ≥0∞), mul_assoc] at this
    refine le_trans (mul_le_mul_right ?_ _) ((ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1 this)
    simp only [worth_union_eq_add_sum_excess (𝔫 := 𝔫) (h · |>.sub (l i)), Finset.sum_add_distrib, ← add_assoc]
    refine add_le_add ?_ Finset.sum_comm.le
    simp only [spannedLength, ← Finset.sum_add_distrib, Finset.sum_comm (γ := Fin (m + 1))]
    refine Finset.sum_le_sum fun D _ => Finset.sum_le_sum fun j _ => le_of_le_of_eq ?_ (((𝕊).space₂.gap_add (up i · j) (fun κ => (𝔫 (l i)).map (φ i κ)) D).trans
      (Finset.sum_congr rfl fun κ _ => (act.respects _).excess (secs' (f' i κ) j) rels_subset D))
    exact (add_comm ..).trans_le (add_le_add le_rfl (((𝕊).G.triangle ..).trans (add_le_of_nonpos_right (inj i D).le)))
  let ψ (x : (I × J) × Fin (m + 1)) (𝔞 : Gens (𝕊).R) := (𝔞.map (φ x.1.1 x.2)).map (act.act (g x.1.1, g x.1.1))
  have spans (x) {𝔞} (s : Spans 𝕊 𝔞) : Spans 𝕊 (ψ x 𝔞) := by simp only [ψ, φ, same]; exact (s.turn _).turn _
  have sa (x : (I × J) × Fin (m + 1)) := spans x (spans_of (secs (f' x.1.1 x.2) x.1.2) (off (f' x.1.1 x.2) x.1.2 · · |>.1))
  let η := ⨆ T : a.𝓣, ∑ i, ∑ j, Δ i j (a.D T)
  replace cheap := (DirectImageDegrees.NearlyGeneratedBy.refine (η := η) cheap Prod.fst (𝔠' := fun x => ψ x (𝔪 x.1.2)) sa (fun x => spans x ((h x.1.2).solid (l x.1.1)).1) (fun _ => Gens.map_mono (up₁ ..))
    (fun _ => Gens.map_mono (up₂ ..)) fun T mT => le_iSup_of_le (ι := a.𝓣) ⟨T, mT⟩ <|
      (gap_fst (𝔟 := fun x : I × J => (Rel x.2 l₀).map (act.act (g x.1, g x.1))) (𝔫' := fun x => ψ x (𝔫 (l x.1.1))) (fun _ => Gens.map_mono (up₁ ..))
        fun _ => Gens.map_mono (Gens.map_mono ((h _).sub _))).trans <| (Fintype.sum_prod_type _).trans_le <| Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          simp only [ψ, ← Gens.map_union]; rw [same]
          exact gap_turn _ (secs' f j) (fun κ => (act.respects _).subset (secs' (f' i κ) j)) (fun _ => (act.respects _).subset rels_subset) _).turn (sa · |>.1)
    (fun x => Prod.map ι ι (c₀ * onSide a.y (g x.1.1 * (c x.1.1 x.2).1⁻¹ * (g x.1.1)⁻¹))) (g := ι (cond a.y c₀.2 c₀.1)) fun _ => by cases a.y <;> exact congrArg ι (mul_one _)
  have back (x 𝔞) : (ψ x 𝔞).map (turn Q mem (Prod.map ι ι (c₀ * onSide a.y (g x.1.1 * (c x.1.1 x.2).1⁻¹ * (g x.1.1)⁻¹)))) = 𝔞.map (act.act (c₀ * (g x.1.1, g x.1.1))) := by
    rw [Prod.map, ← same]; simp only [ψ, φ, Gens.map_map, ← map_mul]
    exact congrArg (fun g => 𝔞.map (act.act g)) (by cases a.y <;> simp [onSide, mul_assoc])
  simp only [back] at cheap
  refine ⟨_, m, _, _, _, rfl, cheap, le_of_eq ?_, fun T mT => ?_⟩
  · rw [mul_left_comm, ← ENNReal.ofReal_natCast (𝓒.index l₀), ← ENNReal.ofReal_mul (by positivity)]; congr 2; field_simp
  have sum {z : I → ℝ≥0∞} (le : ∀ i, 𝓒.index l₀ * z i ≤ δ + δ) : 𝓒.index l₀ * ∑ i, z i ≤ Fintype.card I * (δ + δ) :=
    (Finset.mul_sum ..).trans_le ((Finset.sum_le_card_nsmul _ _ _ fun i _ => le i).trans (nsmul_eq_mul ..).le)
  have one : 𝓒.index l₀ * η ≤ Fintype.card I * (δ + δ) := (ENNReal.mul_iSup ..).trans_le (iSup_le fun T => sum fun i => (mul_le_mul_right le_self_add _).trans (key i T T.2))
  have two := sum fun i => (mul_le_mul_right le_add_self _).trans (key i T mT)
  refine (mul_le_mul_right (add_le_add_left (mul_le_mul_right (?_ : _ ≤ ∑ i, ∑ κ, ∑ j, Δ' i κ j (a.D T)) _) _) _).trans ?_
  · simp only [Fintype.sum_prod_type, ← Gens.map_union]
    exact Finset.sum_le_sum fun i _ => Finset.sum_comm.trans_le <| Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun j _ =>
      ((act.respects _).excess (like i j).1 (Set.union_subset (secs (f' i κ) j) ((h j).rel.subset _)) _).trans_le (le ..)
  refine le_trans (le_of_eq ?_) ((add_le_add (mul_le_mul_right (add_le_add (add_le_add one two) (mul_le_mul_right drift (Fintype.card I))) a.c)
    (mul_le_mul_right (ENNReal.mul_div_le (a := 𝓒.index l₀) (b := ε)) (Fintype.card I))).trans (le_of_eq ?_)) <;> ring

end FormsAsCovers.Blur.ModuleRanks.Layer
