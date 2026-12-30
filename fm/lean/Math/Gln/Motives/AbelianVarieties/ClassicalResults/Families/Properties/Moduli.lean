import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.MasserMatrixLemma.Main

noncomputable section
namespace AbelianMotives.ClassicalResults₂
open ShtukaTheory.Abelian Matrix Polynomial

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace ModJoin
variable {g : ℕ}

abbrev raise (X : Family ℓ g) : Family ℓ g := { X with p₀ := max X.p₀ (ℓ + 1) }

variable {X : Family ℓ g}

theorem le_of_raise {p : ℕ} (h : (raise X).p₀ ≤ p) : X.p₀ ≤ p := (le_max_left _ _).trans h

abbrev raisePatch (P : Patch X) : Patch (raise X) :=
  { f := P.f, r := P.r, d := P.d, p₁ := max P.p₁ (ℓ + 1), tower := P.tower, δ := P.δ }

theorem good {P : Patch X} {p v x} (h : (raisePatch P).Good p v x) : P.Good p v x :=
  ⟨h.prime, (le_max_left _ _).trans h.large, h.mem, h.integral⟩

theorem standard {P : Patch X} (S : P.Standard) : (raisePatch P).Standard where
  pos := S.pos
  large := max_le_max S.large le_rfl
  monic := S.monic
  unit := S.unit
  generic h := S.generic h
  reduces j h := S.reduces j (good h)
  congruent j ϖ h h' := S.congruent j ϖ (good h) (good h')
  parameter := S.parameter
  finite := S.finite
  analytic := S.analytic

theorem hasCurves (h : X.HasCurves) : (raise X).HasCurves := by
  refine top_le_iff.1 (h.ge.trans (sup_le_sup_left (Ideal.span_mono ?_) _))
  rintro _ ⟨P, S, e⟩
  exact ⟨raisePatch P, standard S, e⟩

theorem basic (B : Basic' X) (i : Family.Irreducible X) (w : Family.GalPairing X) : (raise X).Basic where
  smooth := B.smooth
  irreducible := i
  lt_p₀ := (Nat.lt_succ_self ℓ).trans_le (le_max_right _ _)
  gal_torsion := B.gal_torsion
  red_torsion a b hv hp := B.red_torsion a b hv (le_of_raise hp)
  gal_pairing := w
  red_pairing hv hp := B.red_pairing hv (le_of_raise hp)
  principal := B.principal
  theta_same := B.theta_same
  theta_conj := B.theta_conj
  betti_torsion := B.betti_torsion

theorem arithmetic (A : Arithmetic' X) (c : X.HasCurves) (m : Family.Monodromy X) : (raise X).Arithmetic where
  weil hv hp := A.weil hv (le_of_raise hp)
  masser := masser (hasCurves c)
  masserWustholz := A.masserWustholz
  monodromy := m

variable {p : ℕ} {P : ℤ[X]} {j : ℝ[X]} {D : DeligneModule g p P j}

theorem isSimilar {x e c f} (h : X.IsSimilar D x e c f) : (raise X).IsSimilar D x e c f := ⟨h.complex, h.length⟩

theorem isLift {v e x f} (h : X.IsLift D v e x f) : (raise X).IsLift D v e x f where
  on := h.on
  unit := h.unit
  similar := isSimilar h.similar
  integral := h.integral
  fixed := h.fixed
  frobenius := h.frobenius
  conjugate σ fix := by
    obtain ⟨θ, c, I, I', s, u, sim, rest⟩ := h.conjugate σ fix
    exact ⟨θ, c, I, I', s, u, isSimilar sim, rest⟩

end ModJoin

open ModJoin in
theorem moduli_of_leaves (L3 : LGalPairing ℓ) (L4 : LRigid ℓ) (L5 : LMonodromy ℓ)
    (h : ∃ M : Moduli' ℓ, M.HasCurves) : ∃ M : Moduli ℓ, M.Pairing ∧ M.HasCurves := by
  obtain ⟨M, hc⟩ := h
  refine ⟨{
    family g := raise (M.family g)
    basic hg := basic (M.basic hg) (L5 _ _ (M.level hg)).1 (L3 _ _ hg (M.basic hg) M.pairing)
    arithmetic hg := arithmetic (M.arithmetic hg) (hc _ hg) (L5 _ _ (M.level hg)).2
    rigid e e' := L4 _ (fun _ => M.basic) M.pairing M.rigid e e'
    algebraic := M.algebraic
    bound := M.bound
    tsimerman := M.tsimerman
    deligne e hv o := ?_ }, fun e _ hg hx hψ => ?_, fun g hg => hasCurves (hc g hg)⟩
  · obtain ⟨j, dvd, lift⟩ := M.deligne e hv o
    refine ⟨j, dvd, fun g hg hp D => ?_⟩
    obtain ⟨x, f, l, b⟩ := lift g hg (le_of_raise hp) D
    exact ⟨x, f, isLift l, b⟩
  · obtain ⟨c, -, pair⟩ := M.pairing
    exact ⟨c e, pair e hg hx hψ⟩

end AbelianMotives.ClassicalResults₂
