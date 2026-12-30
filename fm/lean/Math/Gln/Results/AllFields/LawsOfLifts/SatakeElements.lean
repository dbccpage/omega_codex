import Gln.Results.AllFields.LawsOfLifts.Statement
import Gln.Results.Clauses.GaloisRepresentations.LGroup.SatakeLemmas

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix
open scoped Classical Pointwise

namespace SectionsAndComplements.Close.LawsOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.FunctorialOperations MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations SatakeAux
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob satI)

section
variable {k K : Fld} {s : ℕ} {E : Fin s → Fld} {n : Fin s → ℕ}

theorem smul_eq_iff (g t : Gal k) : g • (t : Emb k K) = t ↔ (t : GQ)⁻¹ * g * t ∈ Gal K := (eq_comm.trans inv_smul_eq_iff.symm).trans (FunctorialityConsequences.fix_iff g t t)

theorem right_pow (a : ComplexLGroup k E n) (j : ℕ) : (a ^ j).right = a.right ^ j := map_pow SemidirectProduct.rightHom a j

theorem left_zpow {a : ComplexLGroup k E n} {i y} (h : a.right • y = y) (j : ℤ) : (a ^ j).left i y = a.left i y ^ j :=
  map_zpow (entry (.id _) SemidirectProduct.rightHom (fun _ => rfl) i y) ⟨a, h⟩ j

theorem left_pow {a : ComplexLGroup k E n} {i y} (h : a.right • y = y) (j : ℕ) : (a ^ j).left i y = a.left i y ^ j := by
  simpa only [zpow_natCast] using left_zpow h j

variable [NumberField k] [NumberField K]

theorem degree (h : k ≤ K) {v w u} (o : WeilDeligneTheory.Ov (ptV k v) (ptV K w) u) :
    AutomorphicTensorProduct.und h w = v ∧ 0 < AutomorphicTensorProduct.fd h w ∧ ∀ g ∈ (ptV K w).W, deg k (ptV K w).P g = AutomorphicTensorProduct.fd h w * deg K (ptV K w).P g := by
  have O := AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver (h := h) (w := w) (BaseChangeAndInduction.placeUnder_eq_iff_comap₂.1 rfl).symm
  obtain rfl : AutomorphicTensorProduct.und h w = v := AutomorphicRepresentationsGL.CM.pt_inj (mul_mem (inv_mem o.mem) O.mem) (by rw [mul_smul, ← O.eq, o.eq, inv_smul_smul])
  obtain ⟨f, p, q, d, -⟩ := o.exf weil
  have a := (weil.phi (ptV k (AutomorphicTensorProduct.und h w))).2.2
  obtain rfl : f = AutomorphicTensorProduct.fd h w := Nat.pow_right_injective a.1 (q.symm.trans ((weil.phi (ptV K w)).2.2.2.trans ((BaseChangeAndInduction.absNorm_eq_absNorm_placeUnder_pow₂ h w).trans (congrArg (· ^ _) a.2.symm))))
  exact ⟨rfl, p, d⟩

theorem degree_pow {v w} {t γ : GQ} (o : WeilDeligneTheory.Ov (ptV k v) (ptV K w) t⁻¹) (m : γ ∈ WW k (ptV k v).P) (d : deg k (ptV k v).P γ = -1) (j : ℕ) :
    t⁻¹ * γ ^ j * t ∈ WW k (ptV K w).P ∧ deg k (ptV K w).P (t⁻¹ * γ ^ j * t) = -j := by
  have back : t⁻¹⁻¹ * (t⁻¹ * γ ^ j * t) * t⁻¹ = γ ^ (j : ℤ) := by
    rw [zpow_natCast]
    group
  refine ⟨(o.memW weil).2 (by rw [back]; exact zpow_mem m _), (o.deg weil _).trans ?_⟩
  rw [back, weil_deg_zpow₃ weil (ptV k v) m]
  exact (congrArg (_ * ·) d).trans (mul_neg_one _)

theorem frobenius_pow (h : k ≤ K) : ∀ᶠ v in cofinite, ∀ γ : Gal k, (γ : GQ) ∈ WW k (ptV k v).P → deg k (ptV k v).P γ = -1 → ∀ (t : Gal k) w,
    (ptV K w).P = (t : GQ)⁻¹ • (ptV k v).P →
      (t : GQ)⁻¹ * γ ^ AutomorphicTensorProduct.fd h w * t ∈ WW K (ptV K w).P ∧ deg K (ptV K w).P ((t : GQ)⁻¹ * γ ^ AutomorphicTensorProduct.fd h w * t) = -1 := by
  filter_upwards [(BaseChangeAndInduction.ev_ov' (h := h)).1 (SolubleTowers.LocalFactorInductivity₂.ram_ae h)] with v H γ m d t w e
  have o : WeilDeligneTheory.Ov (ptV k v) (ptV K w) (t : GQ)⁻¹ := ⟨h, inv_mem t.2, e⟩
  obtain ⟨u, p, mul⟩ := degree h o
  obtain ⟨m', d'⟩ := degree_pow o m d (AutomorphicTensorProduct.fd h w)
  obtain ⟨a, b, -⟩ := weil.phi (ptV K w)
  have a' := o.leW weil a
  have z := (weil.ker o.mid _ (mul_mem m' (inv_mem a'))).1.1 (by
    rw [weil.mul o.mid _ m' _ (inv_mem a'), weil_deg_inv₂ weil o.mid a']
    exact add_neg_eq_zero.2 (d'.trans ((mul _ a).trans ((congrArg (_ * ·) b).trans (mul_neg_one _))).symm))
  have mem := (mul_mem_cancel_right (inv_mem a)).1 ((weil.le (ptV K w)).1 (Subgroup.relIndex_eq_one.1 (H w u) z))
  exact ⟨mem, mul_left_cancel₀ (Nat.cast_ne_zero.2 p.ne') ((mul _ mem).symm.trans (d'.trans (mul_neg_one _).symm))⟩

theorem roots_of_character (A : Isob K) : ∀ᶠ w in cofinite, ∀ σ ∈ WW K (ptV K w).P, deg K (ptV K w).P σ = -1 → ∀ (m : ℕ) (M : Matrix (Fin m) (Fin m) ℂ) (c : ℕ → SU2),
    (∀ j, (M ^ j).trace = characterAt A (ptV K w).P (σ ^ j) (c j)) → M.charpoly.roots = satI A w := (Loc.sph_ae compatibilityPrerequisites_holds A).mono fun w sp σ p d m M c e => by
  obtain ⟨V, -, par⟩ := Std.exists_rec (A := A) rfl w
  obtain ⟨Q, hQ⟩ := Projector.Image.exists_charpoly ℂ fun j => (M ^ j).trace
  rw [hQ ℂ (.id ℂ) m M fun _ => rfl, ← hQ ℂ (.id ℂ) _ (V.ρ ⟨σ, p⟩) fun j => ?_]
  · exact (System.pol_iff (charpoly_monic _)).1 (System.charpoly_eq compatibilityPrerequisites_holds.supercuspidalCorrespondence₅ par sp _ d)
  · rw [RingHom.id_apply, e, characterAt_ptV, ← par, ← map_pow]
    exact (SatakeAux.character_eq V ((System.unramified_iff compatibilityPrerequisites_holds.supercuspidalCorrespondence₅ par).1 sp).1 (⟨σ, p⟩ ^ j) _).symm

variable [∀ i, NumberField (E i)] (h : ∀ i, k ≤ E i) (A : ∀ i, Isob (E i))

theorem satake_of_character : ∀ᶠ v in cofinite, ∀ T : WW k (ptV k v).P × SU2 →* ComplexLGroup k E n, (∀ g, ((T g).right : GQ) = g.1) →
    (∀ g i (u : Gal k), (u : GQ)⁻¹ * g.1 * u ∈ Gal (E i) → ((T g).left i u).val.trace = characterAt (A i) ((u : GQ)⁻¹ • (ptV k v).P) ((u : GQ)⁻¹ * g.1 * u) g.2) →
    ∀ g, deg k (ptV k v).P g.1 = -1 → IsSatake h A v (T g) := by
  filter_upwards [eventually_all.2 fun i => (frobenius_pow (h i)).and ((BaseChangeAndInduction.ev_ov' (h := h i)).1 (roots_of_character (A i)))] with v H T ri ch g d
  have m : ((T g).right : GQ) ∈ WW k (ptV k v).P := ri g ▸ g.1.2
  refine ⟨m, ri g ▸ d, fun i t w e => ?_⟩
  obtain ⟨a, b⟩ := (H i).1 _ m (ri g ▸ d) t w e
  have a' := ((weil.le (ptV (E i) w)).2 a).2
  refine (H i).2 w (degree (h i) ⟨h i, inv_mem t.2, e⟩).1 _ a b _ _ (fun j => ((g ^ AutomorphicTensorProduct.fd (h i) w) ^ j).2) fun j => ?_
  have c : ((t : GQ)⁻¹ * (T g).right ^ AutomorphicTensorProduct.fd (h i) w * t) ^ j = (t : GQ)⁻¹ * ((g ^ AutomorphicTensorProduct.fd (h i) w) ^ j).1 * t := by
    have := conj_pow (a := (t : GQ)⁻¹) (b := g.1 ^ AutomorphicTensorProduct.fd (h i) w) (i := j)
    rw [inv_inv] at this
    rw [ri]
    exact this
  rw [← Units.val_pow_eq_pow_val, ← left_pow ((smul_eq_iff _ t).2 (by rw [right_pow]; exact a')), ← map_pow, ← map_pow, ch _ i t (c ▸ pow_mem a' j), c, e]

theorem satake_traces : ∀ᶠ v in cofinite, ∀ a a' : ComplexLGroup k E n, IsSatake h A v a → IsSatake h A v a' → a'.right = a.right →
    ∀ i t (j : ℕ), a.right ^ j • t = t → ((a ^ j).left i t).val.trace = ((a' ^ j).left i t).val.trace := by
  filter_upwards [eventually_all.2 fun i => frobenius_pow (h i)] with v H a a' sa sa' _ i y j fix
  obtain ⟨t, w, rfl, -, o⟩ := exists_rep (h i) v y
  obtain ⟨m, d⟩ := degree_pow o sa.1 sa.2.1 j
  have m' : (t : GQ)⁻¹ * a.right ^ j * t ∈ (ptV (E i) w).W := (o.eqW weil).ge ⟨m, (smul_eq_iff (a.right ^ j) t).1 fix⟩
  obtain ⟨c, hc⟩ : AutomorphicTensorProduct.fd (h i) w ∣ j := Int.natCast_dvd_natCast.1 (dvd_neg.1 (Dvd.intro _ (((degree (h i) o).2.2 _ m').symm.trans d)))
  have key {b : ComplexLGroup k E n} (sb : IsSatake h A v b) : ((b ^ (AutomorphicTensorProduct.fd (h i) w * c)).left i t).val.trace = ((satI (A i) w).map (· ^ c)).sum := by
    have f : (b ^ AutomorphicTensorProduct.fd (h i) w).right • (t : Emb k (E i)) = t := by
      rw [right_pow, smul_eq_iff]
      exact ((weil.le (ptV (E i) w)).2 (H i _ sb.1 sb.2.1 t w o.eq).1).2
    rw [pow_mul, left_pow f, Units.val_pow_eq_pow_val, trace_eq_sum_roots_charpoly, Projector.Image.roots_pow, sb.2.2 i t w o.eq]
  rw [hc, key sa, key sa']
end

end SectionsAndComplements.Close.LawsOfLifts
