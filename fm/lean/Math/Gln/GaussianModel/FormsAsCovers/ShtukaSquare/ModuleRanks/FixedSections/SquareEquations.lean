import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.ArbitrarySquare
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.SpanningSections
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.StableIdeals.Equations

set_option maxHeartbeats 800000
noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand FormsAsCovers.Blur.True Diagonal
open Grand.Variety (late ev od)
open scoped ENNReal FormsAsCovers.Blur.True

def Stencil.eqns {R R₂ : Type} [Sections R] [Ring R₂] {k} (P : Stencil R k) (y x : R → R₂) : Set ((ℚ × ℚ) × R₂) := .range fun r => ((P.deg r, P.deg' r), P.eqn y x r)

namespace Fixed
section
variable {R R₂ : Type} [Sections R] [Ring R₂] {k : ℕ} {P : Stencil R k} {y x : R → R₂} {𝓢 : Graded (ℚ × ℚ) R₂}

theorem mem_of_image {𝓡 : Graded ℚ R} {F : ℚ → ℚ × ℚ} {φ : R → R₂} (h : (fun p => (F p.1, φ p.2)) '' 𝓡.all ⊆ 𝓢.all) {t s} (m : s ∈ 𝓡.sec t) : φ s ∈ 𝓢.sec (F t) := h ⟨(t, s), m, rfl⟩

theorem eqns_subset (a : ∀ r i, y (od (P.q r i)) ∈ 𝓢.sec (P.deg r, 0)) (b : ∀ r i, x (od (ev (P.c r i))) ∈ 𝓢.sec (0, P.deg' r)) : P.eqns y x ⊆ 𝓢.all :=
  Set.range_subset_iff.2 fun r => show ∑ i, y (od (P.q r i)) * x (od (ev (P.c r i))) ∈ 𝓢.sec (P.deg r, P.deg' r) from sum_mem fun i _ => by simpa using 𝓢.mul_mem (a r i) (b r i)

theorem row_eq {π 𝓡₀ 𝓡'} {Φ : ℚ × ℚ → ℚ × ℚ → R₂ → R} (f : P.Fits π 𝓡₀ 𝓡') (h : IsRep 𝓢 Φ) (a : ∀ r i, y (od (P.q r i)) ∈ 𝓢.sec (P.deg r, 0))
    (b : ∀ r i, x (od (ev (P.c r i))) ∈ 𝓢.sec (0, P.deg' r)) (agree : ∀ a b T, ∀ s ∈ 𝓡'.sec (b - a), Φ (a, T) (b, T) (y s) = π a b s) (one : ∀ D, ∃ e, Φ D D 1 = od e)
    (shift : ∀ t T T', Φ (t, T) (t, T) 1 = Φ (t, T') (t, T') 1) (other : ∀ t T T' s, x s ∈ 𝓢.sec ((t, T') - (t, T)) → Φ (t, T) (t, T') (x s) = ev s * Φ (t, T) (t, T) 1) (t T r) :
    Φ ((t, T) - (P.deg r, P.deg' r)) (t, T) (P.eqn y x r) = P.row π t r := by
  replace a (i) : y (od (P.q r i)) ∈ 𝓢.sec ((t, T) - (t - P.deg r, T)) := by simpa using a r i
  replace b (i) : x (od (ev (P.c r i))) ∈ 𝓢.sec ((t - P.deg r, T) - (t - P.deg r, T - P.deg' r)) := by simpa using b r i
  refine (h.map_sum _ fun i => Graded.mul_mem' (a i) (b i)).trans (Finset.sum_congr rfl fun i _ => (h.mul (a i) (b i)).trans ?_)
  obtain ⟨e, one⟩ := one (t - P.deg r, T)
  rw [other _ _ _ _ (b i), shift _ _ T, one, (Variety.commute_evenEmbedding_oddEmbedding ..).eq, ← one, ← mul_assoc, h.mul_one (a i), agree _ _ _ _ (f.mem t r i)]; rfl

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A}

theorem fastSubsequence_poly {P : Pair L n} {f} (m : f ∈ P.poly) : ∀ᶠ j in Steady.fast, Steady.fastSubsequence j f ∈ P.poly := by
  obtain ⟨z, h, rfl⟩ := Pair.mem_poly.1 m
  exact (Steady.jump_mk fun _ => z).mono fun j e => Pair.mem_poly.2 ⟨_, fun i => h (j i), e.symm⟩

variable [NeZero (2 * frank n - 2)] (Q : HodgeSquare M) {γ : ℕ → V} (mem : ∀ i, (γ i).1 ∈ thetas n)

theorem side_mem (y) {t : ℚ} {s : M.X.Lim} (m : s ∈ sec M.X.Lim t) : (Q.square mem).side y s ∈ (Q.square mem).graded.sec (both y t 0) :=
  mem_of_image (F := fun t => both y t 0) (φ := fun s : M.X.Lim => (Q.square mem).side y s) (𝓡 := sections M.X.Lim) (Models.onto_subset (Q := Q) (mem := mem) (𝓡 := sections M.X.Lim) y le_rfl) m

theorem pair_eq (t : Fin 2 → ℚ) : ![t 0, t 1] = t := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

include mem in
theorem isProd : IsProd M.X Q.tower Q.y Q.x := ⟨Q.isSquare.x_emb, fun _ _ => rfl, fun {t _ _} a b => by
  have := Models.graded_mem (Q := Q) (mem := mem) ((Q.square mem).graded.mul_mem (side_mem Q mem true a) (side_mem Q mem false b))
  simp only [both, Bool.cond_true, Bool.cond_false, Prod.mk_add_mk, add_zero, zero_add, pair_eq] at this; exact this⟩

theorem exists_near (β) {B : ℚ} (pB : 0 ≤ B) (𝓔 : Finset (ℚ × ℚ)) (le : ∀ D ∈ 𝓔, D.1 ≤ B) {Δ} (pos : 0 < Δ) : ∃ k, ∀ η > 0, ∃ P : Stencil M.X.Lim k,
    P.IsFixed (.range (UltraPower.diag late)) η ∧ (∀ r, P.deg r ∈ Set.Icc 0 (B + 3)) ∧ ∀ D ∈ 𝓔, let S := Q.square mem; let 𝔣 := P.eqns (S.fst ·) (S.snd ·)
      S.G (mult S (S.eqs S.graded β) D) (mult S 𝔣 D) + S.G (mult S 𝔣 D) (mult S (S.eqs S.graded β) D) < Δ := by
  let S := Q.square mem
  let 𝔞 : Set ((Fin 2 → ℚ) × UltraPower Q.F late) := {p | (p.2 ∈ Q.tower.𝒜 (real p.1) ∧ p.2 ∈ Q.pair.poly ∧ Q.pair.Nearly β 1 0 p.2) ∧ 0 ≤ p.1 ∧ p.1 0 ≤ B}
  have tight : IsTight Q.tower 𝔞 := ⟨fun m => m.1.1, fun c m => ⟨⟨by simpa only [zero_add] using Q.tower.mul_mem (Q.tower.const_mem c) m.1.1,
    Q.pair.poly.mul_mem (Q.const_mem c).2 m.1.2.1, m.1.2.2.mul_left (Q.const_mem c).2⟩, m.2⟩, fun m =>
      ((Steady.jump_mem Q.tower fun _ => m.1.1).and ((fastSubsequence_poly m.1.2.1).and (Steady.nearly_fastSubsequence Q.pair m.1.2.2))).mono fun _ h => ⟨h, m.2⟩⟩
  obtain ⟨k, h⟩ := (isProd Q mem).exists_stencil tight ⟨(0, 0), ⟨zero_mem _, zero_mem _, .of_norm norm_zero.le⟩, le_rfl, pB⟩ (fun _ => And.right) (𝓔.image fun D => ![D.1, D.2]) pos
  refine ⟨k, fun η p => (h η p).imp fun P h => ⟨h.1, h.2.1, fun D m => ?_⟩⟩
  have deg (D : ℚ × ℚ) : HodgeSquare.deg (realDeg D) = real ![D.1, D.2] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have im (f) (E : ℚ × ℚ) : S.im f (realDeg (D - E)) = Q.tower.im f (real (![D.1, D.2] - ![E.1, E.2])) := congrArg (Q.tower.im f) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  have a : mult S (P.eqns (S.fst ·) (S.snd ·)) D = multiples Q.tower (fun i => (![P.deg i, P.deg' i], P.eqn (UltraPower.map late Q.y) (UltraPower.map late Q.x) i)) ![D.1, D.2] :=
    iSup_range.trans (iSup_congr fun _ => im _ _)
  have b : mult S (S.eqs S.graded β) D = multiples Q.tower (Subtype.val : 𝔞 → _) ![D.1, D.2] := by
    refine le_antisymm (iSup₂_le fun p x => ?_) (iSup_le fun p => le_iSup₂_of_le ((p.1.1 0, p.1.1 1), p.1.2)
      ⟨⟨(congrArg (p.1.2 ∈ Q.tower.𝒜 ·) ((deg (p.1.1 0, p.1.1 1)).trans (congrArg _ (pair_eq _)))).mpr p.2.1.1, p.2.1.2.1⟩, p.2.1.2.2⟩ ((im _ _).trans (by rw [pair_eq p.1.1])).ge)
    by_cases! neg : ∃ y, first y p.1 < 0
    · rintro _ ⟨ξ, -, rfl⟩
      exact Set.mem_of_eq_of_mem ((congrArg (· • ξ) (Models.graded_eq_zero (Q := Q) (mem := mem) x.1 neg.choose_spec)).trans (zero_smul ..)) (zero_mem _)
    refine (im _ _).trans_le ?_
    obtain l | l := le_or_gt p.1.1 B
    · exact le_iSup (fun p : 𝔞 => Q.tower.im p.1.2 (real (![D.1, D.2] - p.1.1))) ⟨(![p.1.1, p.1.2], p.2), ⟨Models.graded_mem (Q := Q) (mem := mem) x.1, x.1.2, x.2⟩, Fin.forall_fin_two.2 ⟨neg true, neg false⟩, l⟩
    exact Submodule.map_le_iff_le_comap.2 ((Q.tower.Γ_eq_bot fun h => (Rat.cast_pos.1 (h 0)).not_ge (sub_nonpos.2 ((le D m).trans l.le))).trans_le bot_le)
  intro _ _
  exact (congrArg₂ (fun x y : Submodule S.Λ S.Amb => S.G x y + S.G y x) b a).trans_lt (h.2.2 _ (Finset.mem_image_of_mem _ m))

variable {Q mem} {ν : ℝ} {τ : ℚ} {𝓢 : Graded (ℚ × ℚ) (Q.square mem).R} {Φ : ℚ × ℚ → ℚ × ℚ → (Q.square mem).R → M.X.Lim} {k : ℕ} {P : Stencil M.X.Lim k}

variable (Q mem P) in
theorem eventually_row : let S := Q.square mem; ∀ᶠ 𝓢 in S.graded.large, P.eqns (S.fst ·) (S.snd ·) ⊆ 𝓢.all ∧ ∀ ⦃ν τ Φ π 𝓡₀ 𝓡'⦄, IsDirect Q mem true ν τ 𝓢 Φ → P.Fits π 𝓡₀ 𝓡' →
    (∀ a b T, ∀ s ∈ 𝓡'.sec (b - a), Φ (a, T) (b, T) (S.fst s) = π a b s) → ∀ t T r, Φ ((t, T) - (P.deg r, P.deg' r)) (t, T) (P.eqn (S.fst ·) (S.snd ·) r) = P.row π t r := by
  intro S
  filter_upwards [eventually_all.2 fun r => eventually_all.2 fun i => Graded.eventually_mem (side_mem Q mem true (Image.move_mem TestsBoundedBy.odd (P.mem r i))),
    eventually_all.2 fun r => eventually_all.2 fun i => Graded.eventually_mem (side_mem Q mem false (Image.move_mem TestsBoundedBy.odd (Image.move_mem TestsBoundedBy.even (P.mem' r i))))] with 𝓢 a b
  exact ⟨eqns_subset (P := P) (y := fun s => S.fst s) (x := fun s => S.snd s) a b, fun ν τ Φ π 𝓡₀ 𝓡' h f agree =>
    row_eq (R := M.X.Lim) (y := fun s => S.fst s) (x := fun s => S.snd s) f h.isRep a b agree (fun D => (h.one_eq D).imp fun _ => And.right)
      (fun t T T' => h.shift (𝓢.one_mem' (t, T)) (𝓢.one_mem' (t, T')) rfl rfl) fun t T T' s m => h.other (s := s) (a := (t, T)) (b := (t, T')) m rfl⟩

end Fixed
end FormsAsCovers.Blur.ModuleRanks
