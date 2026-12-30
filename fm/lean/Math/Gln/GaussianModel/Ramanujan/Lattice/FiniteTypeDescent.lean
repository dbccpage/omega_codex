import Gln.GaussianModel.Ramanujan.Lattice.Minors
import Gln.GaussianModel.Ramanujan.Lattice.Families

noncomputable section

namespace RamanujanBound

open Filter

theorem Lat.exists_of_close {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] {n : ℕ}
    {g : GL (Fin n) K} {G : Matrix (Fin n) (Fin n) K} (h : ∀ j, (G - g.1).col j ∈ ((g • std O K n).scale 1).sub) :
    ∃ g' : GL (Fin n) K, g' • std O K n = g • std O K n ∧ g'.1 = G := by
  simp only [← ofSub_bot (κ := IsLocalRing.ResidueField O)] at h
  choose E z e using fun j => mem_ofSub.1 (h j)
  obtain ⟨M, m⟩ : IsUnit (1 + Matrix.of (flip E)) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← isUnit_map_iff (IsLocalRing.residue O), RingHom.map_det, map_add,
      show (IsLocalRing.residue O).mapMatrix (.of (flip E)) = 0 from Matrix.ext fun i j => congrFun (z j) i]
    simp
  refine ⟨g * .map (algebraMap O K) M, by rw [mul_smul, smul_std_eq.2 ⟨M, rfl⟩], ?_⟩
  change g.1 * (algebraMap O K).mapMatrix M.1 = G
  rw [m, map_add, map_one, mul_add, mul_one, ← eq_sub_iff_add_eq']
  exact Matrix.ext fun i j => congrFun (e j) i

namespace Affine

variable {F : Local} {k S : Type} [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] {n : ℕ} {A : Affine k F.p S}

theorem Reg.eventually {v : S → F.UnramifiedCompletion k} (h : A.Reg v) :
    ∀ᶠ N : ℕ in atTop, ∃ w : A.W, ∀ s ∈ A.pts, algebraMap _ _ (ev s w) = F.ϖK k ^ N * v s := by
  obtain ⟨N, w, e⟩ := reg_iff.1 h
  filter_upwards [eventually_ge_atTop N] with M l
  exact ⟨.ϖ _ ^ (M - N) * w, fun s p => by simp [e s p, Local.algebraMap_ϖK, ← mul_assoc, ← pow_add, l]⟩

theorem Spanned.exists_digits {L : S → F.WLat k n} {l : ℤ} {s₀ : S} {L₀} (h : A.Spanned L) (lev : ∀ s, (L s).level = l) (low : ∀ s ∈ A.pts, L₀ ≤ L s)
    (p : s₀ ∈ A.pts) : ∃ d ∈ A.ring, d s₀ ≠ 0 ∧ ∀ᶠ N : ℕ in atTop, ∃ (t : Set A.ring) (w : Fin n → Fin n → ℕ → t), t.Finite ∧
      ∀ s ∈ A.pts, d s ≠ 0 → ∃ g : GL (Fin n) (F.UnramifiedCompletion k), g • Lat.std .. = L s ∧
        ∀ i j, algebraMap (F.W k) _ ⟨fun l => (w i j l).1.1 s⟩ = F.ϖK k ^ N * g i j := by
  obtain ⟨G, d, r, -, m, u, h⟩ := h.exists_frame lev p
  obtain ⟨M, le⟩ := Lat.exists_scale_le (.std ..) (L₀.scale 1)
  refine ⟨_, m, (u.map _).ne_zero, ?_⟩
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => (r j i).eventually] with N e
  choose w e using e
  let cut (i j) : A.W := ⟨fun l => if l < N + M then (w i j).coeff l else 0⟩
  refine ⟨insert 0 (.range fun x : _ × _ × Fin (N + M) => (w x.1 x.2.1).coeff x.2.2), fun i j l => ⟨(cut i j).coeff l, ?_⟩, Set.toFinite _, fun s p z => ?_⟩
  · simp only [cut]; split_ifs with c; exacts [.inr ⟨(i, j, ⟨l, c⟩), rfl⟩, .inl rfl]
  obtain ⟨g, b, c⟩ := (h s p).2.2 (Witt.isUnit_iff.2 z.isUnit)
  have (i j : Fin n) : Witt.ϖ _ ^ N * unif (F.W k) ^ M ∣ ev s (cut i j) - ev s (w i j) := by
    rw [((IsDiscreteValuationRing.associated_of_irreducible _ (irreducible_unif _) Witt.irreducible_ϖ).pow_pow.mul_left _).dvd_iff_dvd_left, ← pow_add,
      Witt.pow_dvd_iff, Witt.sub_mem_tail]
    simp +contextual [ev, cut]
  choose E x using this
  obtain ⟨g', b', c'⟩ := Lat.exists_of_close (O := F.W k) (g := g) (G := .of fun i j => algebraMap _ _ (unif (F.W k) ^ M * E i j) + g i j) fun j =>
    b ▸ le.trans (Lat.scale_le_scale.2 (low s p)) (Lat.mem_scale.2 (Lat.mem_std.2 fun i => ⟨E i j, by simp [unifUnit, (irreducible_unif (F.W k)).ne_zero]⟩))
  refine ⟨g', b'.trans b, fun i j => ?_⟩
  change algebraMap _ _ (ev s (cut i j)) = _
  rw [eq_add_of_sub_eq (x i j), c', c]; simp [e i j s p, Local.algebraMap_ϖK]; ring

variable {B : Type} [CommRing B] [Algebra k B] [Algebra.FiniteType k B] (p : ℕ) [Fact p.Prime] [CharP k p] (c f : B)

theorem eval_mem_spec : (· f) ∈ (spec k p B).ring := mem_spec.2 ⟨0, f, by simp⟩

variable (k) in
def slice : Affine k p (B →ₐ[k] k) := (closed_eq (eval_mem_spec p c) (one_mem _)).sub.away (Closed.le_sub _ (eval_mem_spec p f))

variable {p c f}

theorem mem_slice {x : B →ₐ[k] k} : x ∈ (slice k p c f).pts ↔ x c = 1 ∧ x f ≠ 0 := and_congr_left' (and_iff_right trivial)

theorem eval_mem_slice (a : B) : (· a) ∈ (slice k p c f).ring := le_away _ (Closed.le_sub _ (eval_mem_spec p a))

theorem slice_le {g : B} (h : f ∣ g) : (slice k p c f).ring ≤ (slice k p c g).ring := fun φ ⟨N, m⟩ => by
  obtain ⟨a, rfl⟩ := h
  exact ⟨N, Affine.congr _ (mul_mem (Closed.le_sub _ (eval_mem_spec p (a ^ N))) m) fun _ _ => by simp; ring⟩

theorem exists_model {t : Set ((B →ₐ[k] k) → k)} (fin : t.Finite) (sub : t ⊆ (slice k p c f).ring) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (_ : Algebra.FiniteType k R) (_ : IsReduced R) (i : B →ₐ[k] R), i c = 1 ∧ IsUnit (i f) ∧
      (∀ y ∈ (slice k p c f).pts, ∃ x : R →ₐ[k] k, x.comp i = y) ∧ (∀ x y : R →ₐ[k] k, x.comp i = y.comp i → x = y) ∧
      (∀ φ ∈ t, ∃ r, ∀ x : R →ₐ[k] k, x r = φ (x.comp i)) ∧ ∀ r, ∃ (e N : ℕ) (a : B), i a = i f ^ N * r ^ p ^ e := by
  let A := slice k p c f
  let ρ : ((B →ₐ[k] k) → k) →ₐ[k] A.pts → k := .pi fun x => Pi.evalAlgHom k _ x.1
  let j : B →ₐ[k] (B →ₐ[k] k) → k := .pi id
  let R₀ := j.range ⊔ Algebra.adjoin k (insert (j f)⁻¹ t)
  have le : R₀ ≤ A.ring := sup_le (Set.range_subset_iff.2 eval_mem_slice) (Algebra.adjoin_le (Set.insert_subset (inv_mem_away _) sub))
  have m {φ} (h : φ ∈ insert (j f)⁻¹ t) : ρ φ ∈ R₀.map ρ := ⟨φ, Algebra.mem_sup_right (Algebra.subset_adjoin h), rfl⟩
  let i := (ρ.comp j).codRestrict (R₀.map ρ) fun a => ⟨j a, Algebra.mem_sup_left ⟨a, rfl⟩, rfl⟩
  have one : i c = 1 := Subtype.ext (funext fun x => x.2.1.2)
  have unit : IsUnit (i f) := .of_mul_eq_one ⟨_, m (.inl rfl)⟩ (Subtype.ext (funext fun x => mul_inv_cancel₀ x.2.2))
  have root (r) : ∃ (e N : ℕ) (a : B), i a = i f ^ N * r ^ p ^ e := by
    obtain ⟨_, φ, h, rfl⟩ := r
    obtain ⟨N, g, ⟨e, a, h⟩, h'⟩ := le h
    exact ⟨e, N * p ^ e, a, Subtype.ext (funext fun x => (h x trivial).trans (by rw [h' x trivial x.2.1.2, pow_mul, ← mul_pow]; rfl))⟩
  have inj (x y : R₀.map ρ →ₐ[k] k) (e : x.comp i = y.comp i) : x = y := AlgHom.ext fun r => by
    obtain ⟨d, N, a, h⟩ := root r
    replace e (a) : x (i a) = y (i a) := congr($e a)
    exact iterateFrobenius_inj k p d (mul_left_cancel₀ ((unit.map y).pow N).ne_zero (by simpa only [h, map_mul, map_pow, e f, iterateFrobenius_def] using e a))
  let pt (y : A.pts) := (Pi.evalAlgHom k _ y).comp (R₀.map ρ).val
  refine ⟨R₀.map ρ, _, _, (Subalgebra.fg_iff_finiteType _).1 (.map _ (.sup ?_ (Subalgebra.fg_def.2 ⟨_, fin.insert _, rfl⟩))),
    isReduced_of_injective (R₀.map ρ).val Subtype.val_injective, i, one, unit, fun y h => ⟨pt ⟨y, h⟩, rfl⟩, inj, fun φ h => ⟨⟨_, m (.inr h)⟩, fun x => ?_⟩, root⟩
  · rw [← Algebra.map_top]; exact Algebra.FiniteType.out.map _
  · exact (AlgHom.congr_fun (inj x (pt ⟨x.comp i, mem_slice.2 ⟨(congrArg x one).trans (map_one x), (unit.map x).ne_zero⟩⟩) rfl) _).trans rfl

end Affine

end RamanujanBound
