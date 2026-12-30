import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Graded.ColumnFiltration
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Graded.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.BracketRanks

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Grading
open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer hiding lies_inv
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

variable {Λ Ω J κ : Type} [Ring Λ] [Fintype Ω] [Fintype κ] {k : ℕ} {G : Gauge Λ} {a b t w e : ℚ}

theorem telescope [Fintype J] [LinearOrder J] (g : Set J → ℝ) {c : J → ℝ} (h : ∀ j, g (Ioi j) ≤ c j + g (insert j (Ioi j))) : g ∅ ≤ ∑ j, c j + g univ := by
  suffices ∀ s : Finset J, IsUpperSet (s : Set J) → g ∅ ≤ ∑ j ∈ s, c j + g s by simpa using this .univ (by simpa using isUpperSet_univ)
  intro s up
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert j s l i =>
    have e : (s : Set J) = Ioi j := Subset.antisymm l fun b k => (Finset.mem_insert.1 (up (le_of_lt k) (Finset.mem_insert_self ..))).resolve_left (ne_of_gt k)
    rw [Finset.sum_insert fun m => (l j m).false, Finset.coe_insert]; rw [e] at i ⊢; linarith [i (isUpperSet_Ioi j), h j]

section
variable {R : Type} [Sections R] (M : Presentation R Λ k) (π : Rep R)

def line (A : Set (Row R k Unit)) (t : ℚ) : Submodule Λ M.W := ⨆ x ∈ A, (x.src.elim ⊤ (coeffs M)).map (lin M.const fun i => π (t - x.deg) t (od (x.q () i)))

def carried (w : ℚ) (v : κ → Ω → R) (A : Set (Row R k Unit)) : Set (Row R k Ω) := ⋃ i, (·.mul w fun ω _ => v i ω) '' A

def constAction : consts R →+* Module.End Λ M.W := M.const.comp (moveConsts (Layer.lift (paritySiteEmbedding.trans odd)))

abbrev plain (a : ℚ) (s : R) : Row R k Unit := ⟨none, a, fun _ _ => s⟩

variable {M π} {A : Set (Row R k Unit)} {𝓡 : Graded ℚ R} {v : κ → Ω → R} {s : R}

theorem rows_plain (p : 0 ≤ a) (m : s ∈ (sections R).sec a) : Rows {plain (k := k) a s} := ⟨finite_singleton _, fun _ e => e ▸ ⟨p, fun _ _ => m⟩⟩

theorem spans_line : spans M π A t = (line M π A t).map (.pi fun _ => .id) := by simp only [line, Submodule.map_iSup, ← Submodule.map_comp]; rfl

theorem line_plain [NeZero k] : line M π {plain a s} t = .map (M.const (π (t - a) t (od s))) ⊤ := by
  refine iSup_singleton.trans (le_antisymm ?_ ?_) <;> rintro _ ⟨ξ, -, rfl⟩
  exacts [⟨∑ i, ξ i, trivial, by simp [lin_apply]⟩, ⟨Pi.single 0 ξ, trivial, by simp [lin_apply, ← map_sum]⟩]

theorem spans_single [DecidableEq Ω] (rep : IsRep 𝓡 π) : spans M π (⋃ ω : Ω, Row.single ω '' A) t = .pi univ fun _ => line M π A t := by
  simp only [spans, line, iSup_iUnion, iSup_image, ← Submodule.iSup_map_single, Submodule.map_iSup, ← Submodule.map_comp]
  refine iSup_congr fun ω => biSup_congr fun x _ => congrArg (Submodule.map · _) (LinearMap.ext fun ξ => funext fun i => ?_)
  by_cases e : i = ω <;> simp [e, rep.zero, lin_apply]

theorem spans_carried (rep : IsRep 𝓡 π) (full : HasConsts 𝓡) (a : ∀ x ∈ A, x.In 𝓡) (mem : ∀ i ω, v i ω ∈ 𝓡.sec w) :
    spans M π (carried w v A) t = ⨆ i, (line M π A (t - w)).map (.pi fun ω => M.const (π (t - w) t (od (v i ω)))) := by
  refine (iSup_iUnion ..).trans (iSup_congr fun i => (spans_image fun x m => Row.span_mul rep full (a x m) fun ω _ => mem i ω).trans ?_)
  rw [spans_line, ← Submodule.map_comp]; congr 1; ext; simp [lin_apply]

theorem _root_.FormsAsCovers.Summit.Robustness.Rows.carried (h : Rows A) (p : 0 ≤ w) (mem : ∀ i ω, v i ω ∈ (sections R).sec w) : Rows (carried w v A) :=
  rows_iUnion fun i => h.mul p fun ω _ => mem i ω

end

variable {K : Type} [OpField K] {d : ℕ} [NeZero d] {X : Polarised K Unit d} {M : Presentation X.Lim Λ k} {𝓓 : Finset ℚ} {σ : Bool → Formal X.Lim k → ℝ} {u : ℚ}
  {B S T T' : Set (Row X.Lim k Ω)}
set_option maxHeartbeats 800000

theorem constAction_eq (μ : ScaledLengthModel X) {s} (m : s ∈ μ.𝓡.sec (b - a)) : constAction M (μ.π a b s) = M.const (μ.π a b (od (moveHom paritySiteEmbedding s))) :=
  congrArg M.const ((model_move μ.is μ.full _ m).symm.trans (congrArg _ (Grand.Variety.move_move' ..).symm))

theorem spans_images (μ : ScaledLengthModel X) {A θ} {v : κ → Ω → X.Lim} (a : ∀ x ∈ A, Row.In x μ.𝓡) (mθ : θ ∈ μ.𝓡.sec 0) (mem : ∀ i ω, v i ω ∈ μ.𝓡.sec w) :
    spans M μ.π (carried w (fun i ω => θ * moveHom paritySiteEmbedding (ev (v i ω))) A) t = (images (constAction M) μ.π w v (line M μ.π A) t).map ((M.const (μ.π t t (od θ))).compLeft Ω) := by
  have m (i ω) : ev (v i ω) ∈ μ.𝓡.sec (t - (t - w)) := μ.full.move even (by rw [sub_sub_cancel]; exact mem i ω)
  rw [spans_carried μ.is.isRep μ.full a fun i ω => by simpa only [zero_add, sub_sub_cancel] using μ.𝓡.mul_mem mθ (μ.full.move paritySiteEmbedding (m i ω))]
  simp only [images, Submodule.map_iSup, ← Submodule.map_comp, fun i ω => constAction_eq (M := M) μ (m i ω), map_mul od, map_mul M.const,
    fun i ω => μ.is.isRep.mul (c := t) (s := od θ) (s' := od _) (μ.full.move odd (by rwa [sub_self])) (μ.full.move odd (μ.full.move paritySiteEmbedding (m i ω)))]
  rfl

variable (h : IsBracket M G 𝓓 u σ) (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞) (i : Bool)
include h fin
local notation "ρ" => rank M G 𝓓 (σ i)

theorem rank_anti (p : (Formal.mk e B T).Fits (sections _) u) (t : Rows T') (sub : T ⊆ T') : ρ ⟨e, B, T'⟩ ≤ ρ ⟨e, B, T⟩ :=
  h.rank_le_of_within fin p (p.change subset_rfl t) (within_of_subset subset_union_left) (within_of_subset subset_union_left) (within_of_subset sub) i

theorem rank_more (p : (Formal.mk e B T).Fits (sections _) u) (s : Rows S) : ρ ⟨e, B, T⟩ ≤ ρ ⟨e, B, S ∪ T⟩ + 2 * (Formal.mk e S T).mass M G 𝓓 := by
  have := h.rank_near fin (p.change subset_rfl (rows_union.2 ⟨s, p.rel⟩)) p (within_of_subset subset_union_left) i
  rw [(within_of_subset subset_union_left).mass fin p.gen (rows_union.2 ⟨p.gen, p.rel⟩), mul_zero, add_zero] at this
  simpa only [Formal.mass, len_union fin s p.rel p.rel, union_self, (within_of_subset subset_rfl).len fin p.rel p.rel, add_zero] using this

theorem rank_peel (p : (Formal.mk 0 B T).Fits (sections _) u) {A C} (a : (Formal.mk w A C).Fits (sections _) u) (pw : 0 ≤ w) {v : κ → Ω → X.Lim}
    (mem : ∀ i ω, v i ω ∈ (sections _).sec w) (inside : Within M (carried w v A) B) (sub : carried w v C ⊆ T) :
    ρ ⟨0, B, T⟩ ≤ Fintype.card κ * ρ ⟨w, A, C⟩ + ρ ⟨0, B, carried w v A ∪ T⟩ := by
  classical
  suffices ∀ s : Finset κ, ρ ⟨0, B, T⟩ ≤ s.card * ρ ⟨w, A, C⟩ + ρ ⟨0, B, (⋃ j ∈ s, (·.mul w fun ω _ => v j ω) '' A) ∪ T⟩ by
    simpa only [carried, Finset.mem_univ, iUnion_true, Finset.card_univ] using this .univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert j s n k =>
    rw [Finset.card_insert_of_notMem n, Finset.set_biUnion_insert, union_assoc, Nat.cast_succ]
    have r (j) : Rows ((·.mul w fun ω _ => v j ω) '' A) := a.gen.mul pw fun ω _ => mem j ω
    have t := rows_union.2 ⟨rows_iUnion fun j => rows_iUnion fun _ : j ∈ s => r j, p.rel⟩
    have q := (Formal.fits_iff (P := ⟨0, B ∪ (·.mul w fun ω _ => v j ω) '' A, (⋃ j ∈ s, (·.mul w fun ω _ => v j ω) '' A) ∪ T⟩) (w := u)).2
      ⟨rows_union.2 ⟨p.gen, r j⟩, t, by rintro _ (m | ⟨x, m, rfl⟩); exacts [p.low m, by simpa using a.low m]⟩
    have part : Within M ((·.mul w fun ω _ => v j ω) '' A) B := Eventually.mono inside fun _ l t => (spans_mono (B := carried w v A) (subset_iUnion_of_subset j subset_rfl)).trans (l t)
    have one := h.rank_le_of_within fin (A' := B) q (p.change subset_rfl t) (((within_of_subset (subset_refl B)).union part).mono subset_union_left)
      (within_of_subset (subset_union_left.trans subset_union_left)) (within_of_subset subset_rfl) i
    have two := h.rank_onto fin (P := ⟨w, A, C⟩) (P' := ⟨0, (·.mul w fun ω _ => v j ω) '' A, (⋃ j ∈ s, (·.mul w fun ω _ => v j ω) '' A) ∪ T⟩)
      ⟨fun ω _ => v j ω, pw, by simpa using mem j, by simp only [sub_zero, subset_rfl], by
        simpa only [sub_zero] using (iUnion_subset_iff.1 sub j).trans subset_union_right⟩ a (q.change subset_union_right t) (by simp only [sub_zero, subset_rfl]) i
    linarith [h.rank_ext fin q i]

theorem rank_layers [Fintype J] [LinearOrder J] {β : J → Type} [∀ j, Fintype (β j)] (p : (Formal.mk 0 B T).Fits (sections _) u) {A C : J → _} {O}
    (a : ∀ j, (Formal.mk w (A j) (C j)).Fits (sections _) u) (o : Rows O) (pw : 0 ≤ w) {v : ∀ j, β j → Ω → X.Lim} (mem : ∀ j i ω, v j i ω ∈ (sections _).sec w)
    (inside : ∀ j, Within M (carried w (v j) (A j)) B) : let Z (s : Set J) := T ∪ ⋃ j ∈ s, carried w (v j) O
    ρ ⟨0, B, T⟩ ≤ ∑ j, Fintype.card (β j) * ρ ⟨w, A j, C j⟩ + 2 * ∑ t ∈ 𝓓, (∑ j, ((Formal.mk 0 (carried w (v j) (C j)) (Z (Ioi j))).len M G t +
      (Formal.mk 0 (carried w (v j) O) (carried w (v j) (A j) ∪ Z (Ioi j))).len M G t) + (Formal.mk 0 B (Z univ)).len M G t) := by
  intro Z
  have z (s) : Rows (Z s) := rows_union.2 ⟨p.rel, rows_iUnion fun j => rows_iUnion fun _ => o.carried pw (mem j)⟩
  have fits {T} (t : Rows T) := p.change subset_rfl t
  rw [Finset.sum_add_distrib, Finset.sum_comm, mul_add, ← add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine le_trans (le_trans (by simp [Z]) (telescope (fun s => ρ ⟨0, B, Z s⟩) fun j => ?_)) (add_le_add le_rfl (h.rank_le fin (fits (z univ)) i))
  have ra : Rows (carried w (v j) (A j)) := (a j).gen.carried pw (mem j); have rc : Rows (carried w (v j) (C j)) := (a j).rel.carried pw (mem j)
  have ro := o.carried pw (mem j); have za := rows_union.2 ⟨ra, z (Ioi j)⟩; have zc := rows_union.2 ⟨rc, z (Ioi j)⟩
  rw [Finset.sum_add_distrib]
  linarith [rank_more h fin i (fits (z (Ioi j))) rc, rank_peel h fin i (fits zc) (a j) pw (mem j) (inside j) subset_union_left,
    rank_anti h fin i (fits za) (rows_union.2 ⟨ra, zc⟩) (union_subset_union_right _ subset_union_right), rank_more h fin i (fits za) ro,
    rank_anti h fin i (fits (z (insert j (Ioi j)))) (rows_union.2 ⟨ro, za⟩) (by simp only [Z, biUnion_insert]; intro x; simp only [mem_union]; tauto)]

theorem rank_filtered [NeZero k] (μ : ScaledLengthModel X) {θ T N} {r e c : ℝ} (p : (Formal.mk 0 {plain 0 θ} T).Fits (sections _) u) (mθ : θ ∈ μ.𝓡.sec 0) (mT : ∀ x ∈ T, Row.In x μ.𝓡)
    (pw : 0 ≤ w) (pr : 0 ≤ r) (pe : 0 ≤ e) (pc : 0 ≤ c) (top : ∀ t ∈ 𝓓, t ≤ μ.τ)
    (f : Filtered G (constAction M) μ.π μ.𝓡 𝓓 w (fun Y Z => ∃ A C, (Formal.mk w A C).Fits (sections _) u ∧ (∀ x ∈ A ∪ C, Row.In x μ.𝓡) ∧ ρ ⟨w, A, C⟩ ≤ c ∧
      Y ≤ line M μ.π A ∧ line M μ.π C ≤ Z) (fun t => (line M μ.π T t).comap (M.const (μ.π t t (od θ)))) N (.ofReal r) (.ofReal (μ.ν * e))) :
    N * ρ ⟨0, {plain 0 θ}, T⟩ ≤ r * c + 2 * (𝓓.card * e) := by
  classical
  obtain ⟨I, J, _, _, _, _, β, _, v, Y, Z, good, mem, card, small⟩ := f
  choose A C fits mA le lY lZ using good
  have secs {a s} (m : s ∈ μ.𝓡.sec a) := Graded.mem_of_le μ.is.le m
  have q : (Formal.pi 0 (fun _ : I × Fin N => {plain 0 θ}) fun _ => T).Fits (sections _) u :=
    Formal.fits_iff.2 ⟨rows_iUnion p.gen.single, rows_iUnion p.rel.single, by rintro _ ⟨_, ⟨ω, rfl⟩, x, m, rfl⟩; exact p.low (x := x) m⟩
  have gen (μ : ScaledLengthModel X) (t) : spans M μ.π (⋃ ω : I × Fin N, Row.single ω '' {plain 0 θ}) t = .map ((M.const (μ.π t t (od θ))).compLeft _) ⊤ := by
    rw [spans_single μ.is.isRep, line_plain, sub_zero, Submodule.map_top, Submodule.map_top, LinearMap.range_compLeft]
  have o := rows_plain (k := k) le_rfl (sections X.Lim).one_mem
  have mv (j i ω) : θ * moveHom paritySiteEmbedding (ev (v j i ω)) ∈ μ.𝓡.sec w := zero_add w ▸ μ.𝓡.mul_mem mθ (μ.full.move paritySiteEmbedding (μ.full.move even (mem j i ω)))
  have key := rank_layers h fin i q fits o pw (secs <| mv · · ·) fun j => by
    filter_upwards [(fits j).gen.eventually, scaledLengthModels_ring (Graded.eventually_mem (secs mθ)),
      scaledLengthModels_ring (eventually_all.2 fun i => eventually_all.2 fun ω => Graded.eventually_mem (secs (mem j i ω)))] with μ a b c t
    rw [gen, spans_images μ a b c]; exact Submodule.map_mono le_top
  have pν := μ.pos
  replace card : ∑ j, (Fintype.card (β j) : ℝ) ≤ Fintype.card I * r := by simpa [ENNReal.toReal_sum, pr] using ENNReal.toReal_mono (by finiteness) card
  refine le_of_mul_le_mul_left (a := (Fintype.card I : ℝ)) (le_trans ?_ (key.trans ((add_le_add (((Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le j) (Nat.cast_nonneg _)).trans
    (Finset.sum_mul ..).ge).trans (mul_le_mul_of_nonneg_right card pc)) (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ (Fintype.card I * e) fun t mt => ?_) zero_le_two)).trans
      (le_of_eq (by rw [nsmul_eq_mul]; ring))))) (by simpa using Fintype.card_pos)
  · exact le_trans (by simp [mul_assoc, mul_add]) (h.rank_pi fin (fun _ : I × Fin N => p) i).ge
  let ok (S : Set (Row X.Lim k (I × Fin N))) := S.Countable ∧ ∀ x ∈ S, x.In μ.𝓡
  have un {S T} (a : ok S) (b : ok T) : ok (S ∪ T) := ⟨a.1.union b.1, fun x => Or.rec (a.2 x) (b.2 x)⟩
  have all {ι : Type} [Finite ι] {S : ι → _} (a : ∀ i, ok (S i)) : ok (⋃ i, S i) := ⟨countable_iUnion (a · |>.1), fun x m => (mem_iUnion.1 m).elim fun i => (a i).2 x⟩
  have one {S} (a : Rows S) (b : ∀ x ∈ S, Row.In x μ.𝓡) : ok (⋃ ω, Row.single ω '' S) := all fun ω => ⟨a.1.countable.image _, forall_mem_image.2 fun x m ω' j => by
    by_cases e : ω' = ω <;> simp [e, b x m () j]⟩
  have two (j) {S} (a : Rows S) (b : ∀ x ∈ S, Row.In x μ.𝓡) : ok (carried w (fun i ω => θ * moveHom paritySiteEmbedding (ev (v j i ω))) S) :=
    all fun l => ⟨a.1.countable.image _, forall_mem_image.2 fun x m ω c => (μ.𝓡.sec (w + x.deg)).sum_mem (t := .univ) fun e _ => μ.𝓡.mul_mem (mv j l ω) (b x m e c)⟩
  have mo : ∀ x ∈ ({plain 0 1} : Set (Row X.Lim k Unit)), x.In μ.𝓡 := fun _ e _ _ => e ▸ μ.𝓡.one_mem
  have three (s : Set J) := un (one p.rel mT) (all fun j : s => two j o mo)
  simp only [iUnion_coe_set] at three
  have len {S T} (a : ok S) (b : ok T) {Y Z} (y : spans M μ.π S t ≤ .map ((M.const (μ.π t t (od θ))).compLeft _) Y) (z : .map ((M.const (μ.π t t (od θ))).compLeft _) Z ≤ spans M μ.π T t) :
      (Formal.mk 0 S T).len M G t ≤ (G Y Z).toReal / μ.ν := by
    rw [le_div_iff₀' pν, ← ENNReal.ofReal_le_iff_le_toReal (gauge_ne_top fin Y Z), ← Formal.gauge_eq fin (un a b).1 μ (un a b).2 ((sub_zero t).trans_le (top t mt))]
    dsimp only; rw [sub_zero]; exact (G.mono y z).trans (G.map_le ..)
  have whole (j) : images (constAction M) μ.π w (v j) (line M μ.π {plain 0 1}) t = images (constAction M) μ.π w (v j) ⊤ t := iSup_congr fun l => by
    have := constAction_eq (M := M) μ (μ.𝓡.one_mem' (t - w))
    rw [map_one (moveHom paritySiteEmbedding)] at this
    rw [line_plain, sub_zero, ← this, ← Submodule.map_comp, LinearMap.pi_comp]
    simp only [Pi.top_apply, ← Module.End.mul_eq_comp, ← map_mul, fun ω => μ.is.isRep.mul_one (s := ev _) (μ.full.move even (Graded.mem_sub (p := (w, _)) (mem j l ω) t))]
  have tail (s : Set J) : .map ((M.const (μ.π t t (od θ))).compLeft _) ((.pi univ fun _ => (line M μ.π T t).comap (M.const (μ.π t t (od θ)))) ⊔ ⨆ j ∈ s, images (constAction M) μ.π w (v j) ⊤ t) ≤
      spans M μ.π ((⋃ ω, Row.single ω '' T) ∪ ⋃ j ∈ s, carried w (fun i ω => θ * moveHom paritySiteEmbedding (ev (v j i ω))) {plain 0 1}) t := by
    rw [spans_union, spans_single μ.is.isRep, Submodule.map_sup]
    refine sup_le_sup (Submodule.map_le_iff_le_comap.2 fun _ => id) ?_
    simp only [Submodule.map_iSup, ← whole, ← spans_images μ mo mθ (mem _)]
    exact iSup₂_le fun j m => spans_mono (subset_iUnion₂_of_subset j m subset_rfl)
  have ma (j x m) := mA j x (.inl m); have mc (j x m) := mA j x (.inr m)
  refine (add_le_add (Finset.sum_le_sum fun j _ => add_le_add
    (len (two j (fits j).rel (mc j)) (three _) (Y := images (constAction M) μ.π w (v j) (Z j) t) ((spans_images μ (mc j) mθ (mem j)).trans_le
      (Submodule.map_mono (iSup_mono fun _ => Submodule.map_mono (lZ j _)))) (tail _))
    (len (two j o mo) (un (two j (fits j).gen (ma j)) (three _)) (Z := images (constAction M) μ.π w (v j) (Y j) t ⊔ _) (whole j ▸ spans_images μ mo mθ (mem j)).le
      ((Submodule.map_sup ..).trans_le ((sup_le_sup ((Submodule.map_mono (iSup_mono fun _ => Submodule.map_mono (lY j _))).trans (spans_images μ (ma j) mθ (mem j)).ge) (tail _)).trans
        spans_union.ge)))) (len (one p.gen fun _ e _ _ => e ▸ mθ) (three _) (gen μ t).le (tail _))).trans ?_
  have := ENNReal.toReal_mono (by finiteness) (small t mt)
  simp only [defect, ENNReal.toReal_add, ENNReal.toReal_sum, ne_eq, ENNReal.sum_eq_top, ENNReal.add_eq_top, gauge_ne_top fin, or_self, and_false, exists_false, not_false_eq_true,
    implies_true, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (mul_nonneg pν.le pe)] at this
  simp only [← add_div, ← Finset.sum_div]
  exact (div_le_iff₀' pν).2 (this.trans_eq (by ring))

end FormsAsCovers.Summit.Robustness.Grading
