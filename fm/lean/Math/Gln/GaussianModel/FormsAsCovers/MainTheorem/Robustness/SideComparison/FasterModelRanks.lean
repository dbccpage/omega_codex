import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.SlowerModelRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.SheetsAlongUltrafilter
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.DeepModules

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Join
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology FormsAsCovers.Blur.ModuleRanks
open Grand.Variety (late ev od)
open Whole (levels)
open Diagonal.Seeds (twice)
open Set (Icc)
open scoped ENNReal NNReal Grand.Volume
variable {P I : Type} [Divisors P] {d n r N : ℕ} [NeZero d] {X : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready Ω n} (D : Whole.Data X c) {H : (convex P).Convex}

theorem rank_same {ι : Type} {𝒰 : Ultrafilter ι} {L : ι → Ranks.Stage r} {N σ} (h : Ranks.IsRank 𝒰 (L := L) N σ) (unit : ∀ i, (L i).κ.unit = ∅) {M M'} (fit : Ranks.IsFit 𝒰 N M')
    (same : ∀ i, ∃ f : M i ⟶ M' i, ∀ a, RamanujanBound.isoError (f.app a) = 0) : Ranks.IsFit 𝒰 N M ∧ σ M = σ M' := by
  choose f e using same
  have k := Values.isFit_of_le (M'' := M) unit fit fit fun i a => by linarith [e i a, RamanujanBound.isoError_eq ((f i).app a), RamanujanBound.rank_le_tgt ((f i).app a), RamanujanBound.len_nonneg ((M' i).obj a)]
  exact ⟨k, Values.rank_congr h f k fit (.of_forall fun _ _ _ => (e ..).le)⟩

variable (H) in
omit [NeZero d] in
theorem sameDegrees : SameDegrees H H id := ⟨(Tests.Space.polar H).2, 1, one_pos, by simpa using Summit.Transport.convex_zero⟩

variable (H) in
abbrev slower {C : Whole.Charts X} (e : Summit.Model.Shift C.model.self X.self id) := e.map (sameDegrees H).mem

theorem isTurn_same : Values.IsTurn D.same :=
  ⟨⟨.id _, .of_forall fun k s => (congrFun (D.same_ring s) k).trans ((UltraPower.mk_surjective late (s k)).elim fun _ e => by rw [← e, UltraPower.map_mk]; rfl)⟩, fun _ => D.same_ring _,
    fun _ _ => (D.same_ring _).trans (congrArg _ (D.same_ring _).symm)⟩

def originUnit (f : c.M.X.F →ₒ X.self.Fn) (t : ℚ) : X.self.Fnˣ :=
  ⟨f (Far.Halves.Kept.letter (c := c.toSetup) t 1), f (Far.Halves.Kept.letter (c := c.toSetup) (-t) 1),
    by simp [Far.Halves.Kept.letter, ← map_mul, ← AddChar.map_add_eq_mul], by simp [Far.Halves.Kept.letter, ← map_mul, ← AddChar.map_add_eq_mul]⟩

theorem origin_mem (g : c.𝔾) (t : ℚ) : (origins D g t).1 ∈ X.self.secs ((t : ℝ) • D.pole (g.1 • (c.γ 0).1)) := by
  obtain ⟨m, φ, eq, val⟩ := D.scalar (v := ⟨_, c.stable g (c.γ 0)⟩) D.labels.one_mem (Polytopes.smul_mem_thetas (Blur.True.absDet_special _ (c.le g.2)) (c.mem 0))
  have := Far.Halves.scalar_mem (X := X) (t • φ)
  rw [eq, D.label_one] at this
  refine Summit.Model.Over.IsCleared.sections_le_of_le (fun p => ?_) (Set.mem_of_eq_of_mem (congrArg D.hosts.fn ?_) this)
  · simp [map_rat_smul, val, Whole.Data.pole, Rat.smul_def]
  rw [Far.Halves.Kept.letter, map_one, mul_one]; exact (c.M.hom_x ..).trans (congrArg _ (Subtype.ext (smul_comm g.1 (t : ℝ) _)))

theorem areLinked_unit {a b : Deg H} {κ : ℚ} {i} (e : (b - a).1 = (κ : ℝ) • D.unit i) : AreLinked (X.self.all.deg H) a b :=
  let ⟨_, φ, _, val⟩ := D.scalar D.labels.one_mem (c.mem i)
  areLinked_scalar (κ • φ) (e ▸ funext fun _ => by simp [map_rat_smul, val, Whole.Data.unit, c.terms i, Rat.smul_def])

section
variable {𝕋 : Whole.Level → Summit.Near.EvenSiteBaseChange X.self} {p h : Whole.Level → Deg H} {am : ∀ q, Summit.Transport.IsAmple (D.slow.self.all.rich H) (p q)}
  (ample : ∀ q, Summit.Transport.IsAmple (X.self.all.rich H) (h q)) (κ : Whole.Level → Ranks.Kind (X.self.all.deg H)) (link : ∀ q, AreLinked (X.self.all.deg H) (p q) (h q))
local notation "𝐋" => fun q => Values.stage (𝕋 q) (ample q) (κ q)
local notation "𝐒" => fun q => Values.stage (Values.slowCopier (𝕋 q) (Whole.Moving.slower (Whole.SmoothingWithCovers.toMoving (Whole.Data.toSmoothingWithCovers D)))) (am q) (Values.kind _ H ∅)
include link

theorem isFit_res {M} : Ranks.IsFit levels (L := 𝐋) N M → Ranks.IsFit levels (L := 𝐒) N fun q => (slower H D.same).res (M q) :=
  Exists.imp fun _ l => l.mono fun q l n m => ⟨(((link q).nsmul n).same (CategoryTheory.CategoryStruct.id (M q))).1.trans_le (l n m).1, nofun⟩

theorem isRank_lift {σ} (rank : Ranks.IsRank levels (L := 𝐒) N σ) : Ranks.IsRank levels (L := 𝐋) N fun M => σ fun q => (slower H D.same).res (M q) :=
  (isRank_unit (Values.isRank_res (Y := fun _ => X.self) (H := fun _ => H) (g := p) (b := fun q => Values.ample_turn (e := D.same) (sameDegrees H) (am q))
    (fun _ => slower H D.same) rank fun _ => rfl) ample κ link fun _ => rfl).1

theorem rank_side {σ M} {A : ∀ q, Side D.slow H (𝕋 q).base.Cᵐᵒᵖ} {ν : ℕ} {δ : ℝ} (rank : Ranks.IsRank levels (L := 𝐒) N σ)
    (copies : ∃ W : ∀ q, (𝐋 q).Mod, (∀ q, (A q).Restricts (X := X) (fun x => ev (X.self.fn (X.self.all.value x))) id id (W q)) ∧ Ranks.IsFit levels (L := 𝐋) N W ∧
      ∀ σ, Ranks.IsRank levels (L := 𝐋) N σ → |σ W - ν * σ M| ≤ δ) : letI B q := (A q).G.sp (A q).N
    Ranks.IsFit levels (L := 𝐒) N B ∧ |σ B - ν * σ fun q => (slower H D.same).res (M q)| ≤ δ := by
  obtain ⟨W, same, fit, near⟩ := copies
  have h := rank_same (M := fun q => (A q).G.sp (A q).N) rank (fun _ => rfl) (isFit_res D ample κ link fit)
    fun q => Side.Restricts.exists_hom (slower H D.same) (same q) fun _ => congrArg _ (D.same_ring _)
  exact ⟨h.1, (congrArg (|· - _|) h.2).trans_le (near _ (isRank_lift D ample κ link rank))⟩
end

end FormsAsCovers.Summit.Robustness.Join
