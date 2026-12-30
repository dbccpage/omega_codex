import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.FieldActionTorsionFree
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.LatticeVolumesFrames
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.SmallImage

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Laurent Grand.Limit Filter Topology Model.Over MulOpposite
open GaussianFoundations.TestsBoundedBy (even odd)
open FormsAsCovers.Blur.True (Tower Polarised IsScalar)
open Grand.Variety (emb Consts late ev od excess)
open Submodule (span subset_span)
open QuaternionForms (Rk move moveHom)
open scoped ENNReal Pointwise
variable {P I K k : Type} [Divisors P] {d e : ℕ} {X : Summit.Model P d} {distant : Bool} {Z : Widths X distant} {Q : ℕ → P → ℝ} [OpField K] [OpField k] [Consts k X.self.Fn] {m : ℝ}
local notation "𝔽" => X.self.Fn

namespace Whole
variable (S : Whole k X.self.Fn) (O : Set S.U)

abbrev act : 𝔽 →+* Module.End S.Φᵐᵒᵖ S.U := (S.ρ.comp (S.x.toRingHom.comp (moveHom S.J))).comp ev

def times (N : Set 𝔽) : Submodule S.Φᵐᵒᵖ S.U := span _ (Set.image2 (fun s => S.ρ (S.x s)) N O)

abbrev plain (D : P → ℝ) : Plain k 𝔽 where
  toWhole := S
  Γ := .closure {v | ∃ s ∈ X.self.secs D, ∃ u ∈ O, ∃ c, Lies (S.sites '' (Set.range (odd.trans S.J))ᶜ)ᶜ c ∧ op (S.j (S.small c)) • S.ρ (S.x (move S.J (od s))) u = v}
  smul_mem {_ c} off m := by
    refine (AddSubgroup.mem_comap (f := DistribSMul.toAddMonoidHom _ (op (S.j (S.small c))))).1 ((AddSubgroup.closure_le _).2 ?_ m)
    rintro _ ⟨s, i, u, j, b, l, rfl⟩
    exact AddSubgroup.subset_closure ⟨s, i, u, j, b * c, lies_both l off, by simp [mul_smul]⟩

variable {S O}

theorem low (on : ∀ u ∈ O, S.CommutesOff ∅ u) {D} {C : Set 𝔽} (fin : C.Finite) (scalar : ∀ c ∈ C, IsScalar c) {r : ℝ} (pos : 0 ≤ r)
    (big : .ofReal r < Rk (S.times O (C * X.self.secs D)) ⊥) : (S.plain O D).bimodule.Low C r := by
  obtain ⟨n, p, big⟩ : ∃ (n : ℕ) (p : Fin n → X.self.secs D × O), .ofReal r < Rk (span S.Φᵐᵒᵖ (Set.image2 (fun c i => S.ρ (S.x (c * (p i).1)) (p i).2) C .univ)) ⊥ := by
    contrapose! big
    refine le_trans (Rk.mono_left (Submodule.span_le.2 ?_)) (Free.Rk_iSup_le (V := fun p : X.self.secs D × O => span S.Φᵐᵒᵖ ((fun c => S.ρ (S.x (c * p.1)) p.2) '' C))
      fun t => le_trans (Rk.mono_left (iSup_le fun p => Submodule.span_mono ?_)) (big _ (t.equivFin.symm ·)))
    · rintro _ ⟨_, ⟨c, m, s, i, rfl⟩, u, j, rfl⟩; exact Submodule.mem_iSup_of_mem (⟨s, i⟩, ⟨u, j⟩) (subset_span ⟨c, m, rfl⟩)
    · rintro _ ⟨c, m, rfl⟩; exact ⟨c, m, t.equivFin p, trivial, by simp⟩
  let s (i) : 𝔽 := (p i).1
  obtain ⟨g, a⟩ := Grand.Variety.exists_move_on odd (Set.countable_range s)
  obtain ⟨γ, b⟩ := Grand.Variety.exists_move_on S.J (Set.countable_range (od <| s ·))
  obtain ⟨x, all⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range (S.x <| s ·))
  obtain ⟨θ, unit, -, conj⟩ := S.serves.out (γ * g) ∅ x Set.countable_empty nofun
  have mem (i) : S.ρ (S.x (move S.J (od (s i)))) (p i).2 ∈ (S.plain O D).L := by
    obtain ⟨T, sub, count, lies⟩ := (QuaternionForms.lies_move S.J (Grand.Variety.lies_range_odd_oddEmbedding (s i))).exists_countable
    refine ⟨AddSubgroup.subset_closure ⟨_, (p i).1.2, _, (p i).2.2, 1, .of_fixed smul_one, by simp [s]⟩, T, sub.trans (Set.range_comp ..).ge, count, fun c l => ?_⟩
    rw [← map_smul, ← on _ (p i).2.2 c (l.mono (by simp))]
    exact DFunLike.congr_fun ((((emb S.Φ S.E).lies_iff.2 l).apart (S.x.lies_iff.2 lies) disjoint_compl_left).commute.map S.ρ).eq _
  refine (S.plain O D).low (⟨_, mem ·⟩) fin scalar pos (big.le.trans ?_)
  rw [← Rk.map_eq ((Module.End.isUnit_iff _).1 ((unit.map (emb S.Φ S.E)).map S.ρ)).1, Submodule.map_bot]
  refine Rk.mono_left (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 (Set.image2_subset_iff.2 fun c m i _ =>
    Submodule.mem_comap.2 (Set.mem_of_eq_of_mem ?_ (Submodule.smul_mem _ (op (moveHom S.sites θ)) (subset_span ⟨c, m, i, trivial, rfl⟩))))))
  obtain ⟨n, e⟩ := all ⟨i, rfl⟩
  have key : emb S.Φ S.E θ * S.x (s i) = (γ * g) • S.x (s i) * emb S.Φ S.E θ := by simpa only [e] using! conj n
  rw [← map_smul, mul_smul, ← a _ ⟨i, rfl⟩, ← b (move _ _) ⟨i, rfl⟩] at key
  change S.ρ _ (S.ρ _ _) = _ • S.ρ _ (S.ρ _ _)
  rw [← map_smul, ← map_smul, ← on _ (p i).2.2 θ (by simpa using OpField.lies θ)]
  simp only [← Module.End.mul_apply, ← map_mul S.ρ]
  rw [map_mul S.x, ← (((scalar c m).map S.x).commute _).left_comm]; exact congrArg (fun z => S.ρ (_ * z) _) key

theorem le_excess {A B : Set 𝔽} {ε Λ} (h : Among ε A B) : excess S.Φ Λ (S.x '' A) ∅ ≤ ε + excess S.Φ Λ (S.x '' B) ∅ := by
  obtain ⟨y, n, h⟩ := h
  refine (Grand.Variety.excess_triangle ..).trans (add_le_add ((Grand.Variety.excess_le_norm (y := S.x y) (Set.image_subset_iff.2 fun a m => ?_)).trans (by simpa)) le_rfl)
  obtain ⟨b, m, dvd⟩ := h a m
  exact Submodule.mem_sup.2 ⟨S.x b, m.elim (by simp +contextual) (subset_span ⟨b, ·, rfl⟩), _, map_dvd S.x dvd, by simp⟩
end Whole

variable {Y : Polarised K Unit e} (Z Q) (f : Y.F →ₒ X.self.Fn) (c : LevelIndexing I) (𝒰 : Ultrafilter I)

def Generates : Prop := ∀ (j : ℕ) ⦃a : ℚ⦄ ⦃ε : ℝ⦄, 0 < a → 0 < ε → ∃ C ⊆ Y.tower.scalars fun _ => a, C.Finite ∧
  X.self.secs ((a : ℝ) • Q j) ≤ ⨆ s ∈ C, (X.self.secs (ε • Q j)).map (Grand.Variety.lmul _ (f s))

structure Widths.Seeds (S : I → Whole k 𝔽) (O : ∀ q, Set (S q).U) (Γ : (P → ℝ) → ∀ q, Submodule (S q).Φᵐᵒᵖ (S q).U) (e : ℕ) (m : ℝ) : Prop where
  pos : 0 < m
  lattices : Z.Lattices Q c 𝒰 (fun _ => Rk) (S · |>.act) Γ
  odd (q) : ∀ u ∈ O q, (S q).CommutesOff ∅ u
  narrow : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ q in 𝒰, (S q).times (O q) (X.self.secs (δ • Z.W (c.idx q))) ≤ Γ (ε • Z.W (c.idx q)) q
  big {a : ℚ} {r : ℝ} : 0 < a → 0 < r → r < m * a ^ e → ∃ j, ∀ᶠ q in 𝒰, .ofReal r < Rk ((S q).times (O q) (X.self.secs ((a : ℝ) • Q j))) ⊥

abbrev Widths.width (q : I) : P → ℝ := (1 / (c.term q + 1) : ℝ) • Z.W (c.idx q)

variable {Z Q f c 𝒰}

theorem LevelIndexing.Runs.width_le (h : c.Runs 𝒰) {ε : ℝ} (p : 0 < ε) : ∀ᶠ q in 𝒰, Z.width c q ≤ ε • Z.W (c.idx q) :=
  ((tendsto_one_div_add_atTop_nhds_zero_nat.comp (h.term.mono_right Nat.hyperfilter_le_atTop)).eventually_le_const p).mono fun _ l => smul_le_smul_of_nonneg_right l (Z.nonneg _)

theorem Widths.Seeds.grows {S : I → Whole k 𝔽} {O Γ} (h : Z.Seeds Q c 𝒰 S O Γ e m) (gen : Generates Q f) (le : Q ≤ Z.W) :
    Z.Grows Q f c 𝒰 (fun q => ((S q).plain (O q) (Z.width c q)).bimodule) Γ m := by
  refine ⟨h.pos, h.lattices, fun ε p => ?_, fun {a r} pa pr lt => ?_⟩
  · obtain ⟨δ, p, k⟩ := h.narrow ε p
    filter_upwards [k, h.lattices.runs.width_le (Z := Z) p] with q k l u m
    refine (AddSubgroup.closure_le (Γ _ q).toAddSubgroup).2 ?_ m.1
    rintro _ ⟨s, i, u, j, b, -, rfl⟩; exact Submodule.smul_mem _ _ (k (subset_span ⟨_, move_mem_sections_of_mem _ (move_mem_sections_of_mem _ (IsCleared.sections_le_of_le l i)), u, j, rfl⟩))
  obtain ⟨j, big⟩ := h.big pa pr lt
  choose C sub fin gen using fun i : ℕ => gen j pa (Nat.one_div_pos_of_nat (n := i))
  refine ⟨C, sub, fin, (big.and (h.lattices.runs.later fun _ => j)).mono fun q ⟨big, l⟩ => Whole.low (h.odd q) ((fin _).image _)
    (Set.forall_mem_image.2 fun _ m => (Y.tower.scalar (sub _ m)).map f) pr.le (big.trans_le (Rk.mono_left (Submodule.span_le.2 (Set.image2_subset_iff.2 fun s m u i => ?_))))⟩
  refine Submodule.iSup_induction _ (motive := fun s => (S q).ρ ((S q).x s) u ∈ (S q).times _ _) (SetLike.le_def.1 ((gen (c.term q)).trans iSup_subtype'.le) m) ?_ (by simp)
    fun _ _ a b => by simpa using add_mem a b
  rintro b _ ⟨s, m, rfl⟩
  exact subset_span ⟨_, Set.mul_mem_mul ⟨b, b.2, rfl⟩ (IsCleared.sections_le_of_le (smul_le_smul_of_nonneg_left ((le j).trans (Z.mono l)) (by positivity)) m), u, i, rfl⟩

end FormsAsCovers.Summit.Robustness.Bridge
