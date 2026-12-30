import Gln.GaussianModel.Ramanujan.Module.Defs
import Gln.GaussianModel.Ramanujan.Module.Free.Defs
import Gln.GaussianModel.Ramanujan.Stability.RoughCuts.Main

namespace RamanujanBound.Axes
open CategoryTheory Limits Slicing

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R]

instance (ι : Type) : PreservesColimitsOfShape (Discrete ι) (𝔸.U R) := comp_preservesColimitsOfShape ..

theorem isFin_of_retract {X Y : 𝔸.Large R} (i : Retract X Y) (h : isFin _ Y) : isFin _ X := by
  have l a j : X.hl a j ≤ Y.hl a j := by
    simpa only [i.retract, Large.hl] using (Large.hrank_comp_le_left i.i i.r a j).trans (Large.hrank_le_tgt ..)
  choose N z using fun n : ℕ => Large.exists_degrees h (n • 𝔸.h)
  have z (j : ℤ) (b : (Finset.range (r + 1)).sup N < |j|) n (m : n ≤ r) : Y.hl (n • 𝔸.h) j = 0 :=
    z n j (lt_of_le_of_lt (mod_cast Finset.le_sup (f := N) (by simpa [Nat.lt_succ_iff])) b)
  refine lt_of_le_of_lt ?_ h
  rw [Large.esize_eq _ z, Large.esize_eq _ fun j b n m => nonpos_iff_eq_zero.1 ((l ..).trans (z j b n m).le)]
  gcongr; apply l

theorem Regular.hasFree (h : 𝔸.Regular) : ∃ v, ∀ s : Scale r, v ≤ s.v → ∀ (R : Type) [Ring R] [BigLength R] [SameChar B R],
    HasFree (s.lines R) (𝔸.U R) (s.ε / 16) := by
  obtain ⟨M, gen⟩ := h.generated
  obtain ⟨M', built⟩ := exists_built_up_push r
  refine ⟨M + M', fun s l R _ _ _ => ?_⟩
  have := s.pos; have := s.le
  refine .of_adjunction (F := (lines r).toSpace.push R ⋙ 𝔸.free R) ((upAdj r R).comp (𝔸.freeAdj R)) (by linarith) (by linarith) fun θ E b => ?_
  obtain ⟨f, b⟩ : ∃ f, (s.lines R).below (θ + 0 + s.ε / 16 * (M' / (s.v + 1))) ⟨(up r R).obj (((lines r).toSpace.push R).obj E.obj), f⟩ := by
    have k := built R E.obj
    generalize (up r R).obj (((lines r).toSpace.push R).obj E.obj) = X at k
    induction k with
    | of k => obtain ⟨p, a, m, rfl⟩ := k; exact ⟨_, (s.turns_twist R m).below ((Lines.turns_perm s.point p).below b)⟩
    | zero z => exact ⟨.of_isZero z, .zero (FinPart.isZero_iff.2 z)⟩
    | ext t _ _ a c => exact ⟨t.fin₂ a.fst c.fst, IsExt.below₂ (FinPart.isExt_iff.2 t) a.snd c.snd⟩
    | shift _ a => exact ⟨isFin_shift.2 a.fst, (a.snd.shift 1).of_iso (ObjectProperty.isoMk _ (FinPart.shiftIso ..))⟩
    | retract i _ a =>
      exact ⟨isFin_of_retract i a.fst, (s.lines R).below_iff.2 fun _ u => FinPart.perp_iff.2 ((FinPart.perp_iff.1 (a.snd.perp u)).retract_left i)⟩
  refine (gen R _).map (up r R) ?_
  rintro _ ⟨n, m, rfl⟩
  refine Generated.iso (((s.turns_twist R (a := fun _ => n) fun _ => m).below b).mono ?_).lower ((upTwist r R n).app _).symm
  have : (M' + M : ℝ) / (s.v + 1) ≤ 1 := div_le_one_of_le₀ (by norm_cast; omega) (by positivity)
  rw [add_div] at this; nlinarith

theorem exists_standard (h : 𝔸.Regular) : ∃ v, ∀ s : Scale r, v ≤ s.v → ∀ (R : Type) [Ring R] [BigLength R] [SameChar B R],
    ∃ σ : Stability (𝔸.Mod R), Standard s σ := by
  refine h.hasFree.imp fun v k s l R _ _ _ => ?_
  have : PreservesLimitsOfShape (Discrete ℕ) (𝔸.U R) := comp_preservesLimitsOfShape ..
  have := s.pos; have := s.le; have := s.one_le_C
  obtain ⟨σ, z, t, b, u, c⟩ := (k s l R).exists_stability (δ := s.ε / 8) ⟨Lines.stab_milnor _, ⟨s.C, by linarith, s.norm_le_mass_lines⟩, _, s.mass_lines_le⟩
    ⟨by linarith, esize_U_le s, esize_le_U s⟩ (by linarith) (by linarith) (by ring)
  exact ⟨σ, z, t, b _ _, u _ _, fun L t u => c _ _ _ L t u.mono⟩

end RamanujanBound.Axes
