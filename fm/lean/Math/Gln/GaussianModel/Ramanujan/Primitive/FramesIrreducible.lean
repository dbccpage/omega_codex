import Gln.GaussianModel.Ramanujan.Primitive.PairsIrreducible
import Gln.GaussianModel.Ramanujan.Tube.Components.Frame

noncomputable section

namespace RamanujanBound.Tube

open Submodule Module Matrix Primitive

variable {k : Type} [Field k] {m r r' : ℕ} {I : Finset (Fin (m + 1))}

abbrev colSpan (M : Matrix (Fin (m + 1)) (Fin (m + 1)) k) (I : Finset (Fin (m + 1))) : Submodule k (Fin (m + 1) → k) := span k (M.col '' I)

theorem mem_colSpan {A : GL (Fin (m + 1)) k} {v} : v ∈ colSpan A.1 I ↔ ∀ i ∉ I, (A⁻¹.1 *ᵥ v) i = 0 := by
  refine ⟨fun h i n => span_le (p := LinearMap.ker (LinearMap.proj i ∘ₗ A⁻¹.1.mulVecLin)) |>.2 ?_ h, fun h => ?_⟩
  · rintro _ ⟨j, m, rfl⟩
    exact congr($(A.inv_mul) i j).trans (one_apply_ne fun e => n (e ▸ m))
  have : v = ∑ i, (A⁻¹.1 *ᵥ v) i • A.1.col i := by
    conv_lhs => rw [← one_mulVec v, ← A.mul_inv, ← mulVec_mulVec, mulVec_eq_sum]
    simp only [op_smul_eq_smul]; rfl
  rw [this]
  exact sum_mem fun i _ => if m : i ∈ I then smul_mem _ _ (subset_span ⟨i, m, rfl⟩) else by rw [h i m]; simp

theorem keeps_iff_colSpan {A : GL (Fin (m + 1)) k} {M} : Keeps I (A⁻¹.1 * M) ↔ ∀ j ∈ I, M.col j ∈ colSpan A.1 I := by
  simp only [mem_colSpan]; exact forall₂_comm

theorem finrank_colSpan (A : GL (Fin (m + 1)) k) : finrank k (colSpan A.1 I) = I.card := by
  rw [colSpan, Set.image_eq_range]
  exact (finrank_span_eq_card ((linearIndependent_cols_of_isUnit A.isUnit).comp _ Subtype.val_injective)).trans (by simp)

theorem comp_mem_colSpan (σ : k →+* k) {A : GL (Fin (m + 1)) k} {L : Submodule k (Fin (m + 1) → k)} (d : finrank k L ≤ I.card)
    (h : ∀ j ∈ I, ∃ u ∈ L, σ ∘ u = A.1.col j) {v} (hv : v ∈ L) : σ ∘ v ∈ colSpan A.1 I := by
  obtain ⟨E, -, c, e, -⟩ := exists_finset_span_eq_linearIndepOn k (L : Set (Fin (m + 1) → k))
  rw [span_eq] at c e
  let φ : (Fin (m + 1) → k) →ₛₗ[σ] Fin (m + 1) → k := ⟨⟨(σ ∘ ·), by intros; ext; simp⟩, by intros; ext; simp⟩
  have le : L ≤ (span k (.range fun u : E => φ u)).comap φ := e.ge.trans (span_le.2 fun u m => subset_span ⟨⟨u, m⟩, rfl⟩)
  rw [eq_of_le_of_finrank_le (S₁ := colSpan A.1 I) (span_le.2 <| Set.image_subset_iff.2 fun j l => let ⟨_, m, e⟩ := h j l; by
    rw [Set.mem_preimage, ← e]; exact le m) ((finrank_range_le_card fun u : E => φ u).trans (by simpa [finrank_colSpan, c]))]
  exact le hv

namespace Frame

variable (k r r' I) in
def funs : Subalgebra k (Frame k r r' I → k) :=
  Algebra.adjoin k (⋃ i, ⋃ j, {fun w => w.A.1 i j, fun w => w.B.1 i j, fun w => w.A⁻¹.1 i j, fun w => w.B⁻¹.1 i j})

def entries (w : Frame k r r' I) (p : Fin (m + 1) × Bool × Fin (m + 1)) : k := (cond p.2.1 w.A w.B).1 p.1 p.2.2

variable (k m) in
def generic (b : Bool) : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin (m + 1) × Bool × Fin (m + 1)) k) := .of fun i j => .X (i, b, j)

theorem map_generic (g : Fin (m + 1) × Bool × Fin (m + 1) → k) (b) :
    (MvPolynomial.aeval g).mapMatrix (generic k m b) = .of fun i j => g (i, b, j) := by ext; simp [generic]

theorem exists_fraction {f} (h : f ∈ funs k r r' I) : ∃ P Q : MvPolynomial _ k, ∀ w : Frame k r r' I,
    MvPolynomial.aeval w.entries Q ≠ 0 ∧ MvPolynomial.aeval w.entries P = MvPolynomial.aeval w.entries Q * f w := by
  have inv (b i j) : ∃ P Q : MvPolynomial _ k, ∀ w : Frame k r r' I, MvPolynomial.aeval w.entries Q ≠ 0 ∧
      MvPolynomial.aeval w.entries P = MvPolynomial.aeval w.entries Q * (cond b w.A w.B)⁻¹.1 i j := by
    refine ⟨(generic k m b).adjugate i j, (generic k m b).det, fun w => ?_⟩
    have e : (MvPolynomial.aeval w.entries).mapMatrix (generic k m b) = (cond b w.A w.B).1 := map_generic ..
    have := congr($(AlgHom.map_adjugate (MvPolynomial.aeval w.entries) (generic k m b)) i j)
    rw [AlgHom.map_det, e]
    exact ⟨GeneralLinearGroup.det_ne_zero _, this.trans (by rw [e]; simp [inv_def, GeneralLinearGroup.det_ne_zero])⟩
  induction h using Algebra.adjoin_induction with
  | mem f h =>
    obtain ⟨i, j, rfl | rfl | rfl | rfl⟩ := Set.mem_iUnion₂.1 h
    exacts [⟨.X (i, true, j), 1, by simp [entries]⟩, ⟨.X (i, false, j), 1, by simp [entries]⟩, inv true i j, inv false i j]
  | algebraMap c => exact ⟨.C c, 1, by simp⟩
  | add f g _ _ a b =>
    obtain ⟨⟨P, Q, a⟩, P', Q', b⟩ := And.intro a b
    exact ⟨P * Q' + P' * Q, Q * Q', fun w => by simp only [map_add, map_mul, Pi.add_apply]; grind⟩
  | mul f g _ _ a b =>
    obtain ⟨⟨P, Q, a⟩, P', Q', b⟩ := And.intro a b
    exact ⟨P * P', Q * Q', fun w => by simp only [map_mul, Pi.mul_apply]; grind⟩

variable (F : Local) [IsAlgClosed k] [Algebra F.𝔽 k]

theorem exists_ringHom {r : ℕ} (h : r ∣ F.q) : ∃ σ : k →+* k, ⇑σ = (· ^ r) ∧ Function.Surjective σ := by
  have := F.charP_closed k
  obtain ⟨e, -, rfl⟩ := (Nat.dvd_prime_pow F.p_prime).1 (F.q_eq ▸ h)
  exact ⟨iterateFrobenius k F.p e, rfl, (bijective_iterateFrobenius ..).2⟩

theorem isPrime_entries (hq : r * r' = F.q) (zero : 0 ∉ I) :
    (MvPolynomial.vanishingIdeal k (.range (entries : Frame k r r' I → _))).IsPrime := by
  obtain ⟨σ, hσ, sur⟩ := exists_ringHom (k := k) F (Dvd.intro _ hq)
  obtain ⟨τ, hτ, sur'⟩ := exists_ringHom (k := k) F (Dvd.intro_left _ hq)
  let N (p : Fin (m + 1) × Bool × Fin (m + 1)) : ℕ := cond p.2.1 (if p.2.2 ∈ I then F.q else 1) r
  let T := columns F k (m + 1) I.card (fun j : Bool × Fin (m + 1) => j.2 ∈ I) (·.2 ∈ insert 0 I)
  have into (w : Frame k r r' I) : ∃ g ∈ T, (fun p => g p ^ N p) = w.entries := by
    let ρ := (RingEquiv.ofBijective σ ⟨σ.injective, sur⟩).symm
    have pow_root (x) : ρ x ^ r = x := (congrFun hσ _).symm.trans (ρ.symm_apply_apply x)
    have root_pow (x) : ρ (x ^ r) = x := by rw [map_pow, pow_root]
    let θ := (RingEquiv.ofBijective τ ⟨τ.injective, sur'⟩).symm
    have pow_root' (x) : θ x ^ r' = x := (congrFun hτ _).symm.trans (θ.symm_apply_apply x)
    let B := w.B.map ρ.toRingHom
    have up : Keeps (insert 0 I) (B⁻¹.1 * w.A.1) := by
      rw [show w.A.1 = (w.map ρ.toRingHom).A.1.map (· ^ r) from Matrix.ext fun _ _ => (pow_root _).symm]
      exact (w.map ρ.toRingHom).upper
    have lo : Keeps I ((w.A.map (θ.trans ρ).toRingHom)⁻¹ * B).1 := by
      rw [Units.val_mul, show B.1 = (w.map (θ.trans ρ).toRingHom).B.1.map (· ^ r') from
        Matrix.ext fun _ _ => (congrArg ρ (pow_root' _).symm).trans (map_pow ..)]
      exact (w.map (θ.trans ρ).toRingHom).lower
    have lo := lo.inv
    rw [_root_.mul_inv_rev, inv_inv, Units.val_mul, keeps_iff_colSpan] at lo
    rw [keeps_iff_colSpan] at up
    have back (x) : ρ (θ x) ^ F.q = x := by rw [← hq, pow_mul, pow_root, pow_root']
    refine ⟨fun p => cond p.2.1 (if p.2.2 ∈ I then ρ (θ (w.A.1 p.1 p.2.2)) else w.A.1 p.1 p.2.2) (B.1 p.1 p.2.2),
      ⟨colSpan B.1 I, colSpan B.1 (insert 0 I), B.1.col 0, (finrank_colSpan B).le, by simp [colSpan, Set.image_insert_eq, span_insert, sup_comm],
        span_le.2 (Set.image_subset_iff.2 fun j l => ?_), ?_⟩, ?_⟩
    · refine (span_le.2 (Set.image_subset_iff.2 fun j l => up j (Finset.mem_insert_of_mem l)) : colSpan w.A.1 I ≤ _) ?_
      convert keeps_iff_colSpan.1 w.lower j l
      ext; simp [frobVec, B, ← hq, pow_mul, pow_root]
    · rintro ⟨_ | _, j⟩ l <;> by_cases h : j ∈ I <;> simp only [h, cond, ite_true, ite_false]
      exacts [subset_span ⟨j, h, rfl⟩, subset_span ⟨j, l, rfl⟩, lo j h, up j l]
    · ext ⟨i, _ | _, j⟩ <;> by_cases h : j ∈ I <;> simp [N, h, entries, B, pow_root, back]
  let Δ := (generic k m true).det * (generic k m false).det
  have onto (g) (h : g ∈ T) (d : MvPolynomial.aeval (fun p => g p ^ N p) Δ ≠ 0) : ∃ w : Frame k r r' I, w.entries = fun p => g p ^ N p := by
    obtain ⟨L, L', x, dim, step, frob, h⟩ := h
    simp only [Δ, map_mul, AlgHom.map_det, map_generic, mul_ne_zero_iff] at d
    have dim' : finrank k L' ≤ (insert 0 I).card := by
      rw [← step, Finset.card_insert_of_notMem zero]
      exact (finrank_add_le_finrank_add_finrank ..).trans (add_le_add dim (by simpa using finrank_span_le_card ({x} : Set _)))
    have lo (b) (j) (l : j ∈ I) : (fun i => g (i, b, j)) ∈ L := by simpa [l] using h (b, j)
    have hi (b) (j) (l : j ∈ insert 0 I) : (fun i => g (i, b, j)) ∈ L' :=
      if e : j ∈ I then step.le (mem_sup_left (lo b j e)) else by simpa [e] using h (b, j) l
    refine ⟨⟨.mkOfDetNeZero _ d.1, .mkOfDetNeZero _ d.2, keeps_iff_colSpan.2 fun j l => ?_, keeps_iff_colSpan.2 fun j l => ?_⟩,
      by ext ⟨i, _ | _, j⟩ <;> rfl⟩
    · rw [← hσ]
      refine comp_mem_colSpan σ (v := fun i => g (i, true, j) ^ N (i, true, j)) dim' (fun j l => ⟨_, hi false j l, hσ ▸ rfl⟩) ?_
      by_cases e : j ∈ I
      · simp only [N, e]; exact frob (lo true j e)
      · simpa [N, e] using hi true j l
    · convert comp_mem_colSpan (frobScalar F k) (A := .mkOfDetNeZero _ d.1) dim
        (fun j l => ⟨_, lo true j l, by ext; simp [N, l]⟩) (lo false j l) using 1
      ext; simp [N, ← hq, pow_mul]
  let φ := MvPolynomial.aeval (R := k) fun p => (.X p ^ N p : MvPolynomial _ k)
  have prime : ((MvPolynomial.vanishingIdeal k T).comap φ).IsPrime := isPrime_columns.comap _
  have mem (f) : f ∈ (MvPolynomial.vanishingIdeal k T).comap φ ↔ ∀ g ∈ T, MvPolynomial.aeval (fun p => g p ^ N p) f = 0 := by
    simp only [Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_iff, φ, MvPolynomial.comp_aeval_apply, map_pow, MvPolynomial.aeval_X]
  have le : (MvPolynomial.vanishingIdeal k T).comap φ ≤ MvPolynomial.vanishingIdeal k (.range (entries : Frame k r r' I → _)) := by
    rintro f z _ ⟨w, rfl⟩
    obtain ⟨g, h, e⟩ := into w
    exact e ▸ (mem f).1 z g h
  convert prime
  refine le_antisymm (fun f z => (prime.mem_or_mem (y := Δ) ((mem _).2 fun g h => ?_)).resolve_right fun z => ?_) le
  · rw [map_mul, mul_eq_zero, or_iff_not_imp_right]
    exact fun d => z _ (onto g h d)
  · have := le z _ ⟨⟨1, 1, by simp [← hσ, Keeps.one], by simp [← hτ, Keeps.one]⟩, rfl⟩
    simp only [Δ, map_mul, AlgHom.map_det, map_generic, mul_eq_zero] at this
    exact this.elim (det_one.trans_ne one_ne_zero) (det_one.trans_ne one_ne_zero)

theorem isDomain_functionRing (hq : r * r' = F.q) (zero : 0 ∉ I) : IsDomain (funs k r r' I) := by
  have prime := isPrime_entries (k := k) F hq zero
  have : Nonempty (Frame k r r' I) := not_isEmpty_iff.1 fun _ => prime.one_notMem (by simp)
  have : NoZeroDivisors (funs k r r' I) := ⟨fun {f g} e => by
    obtain ⟨P, Q, a⟩ := exists_fraction f.2
    obtain ⟨P', Q', b⟩ := exists_fraction g.2
    refine (prime.mem_or_mem (x := P) (y := P') ?_).imp (fun z => ?_) fun z => ?_
    · rintro _ ⟨w, rfl⟩
      rw [map_mul, (a w).2, (b w).2, mul_mul_mul_comm, show f.1 w * g.1 w = 0 from congr($(e).1 w), mul_zero]
    · ext w; exact eq_zero_of_ne_zero_of_mul_left_eq_zero (a w).1 ((a w).2.symm.trans (z _ ⟨w, rfl⟩))
    · ext w; exact eq_zero_of_ne_zero_of_mul_left_eq_zero (b w).1 ((b w).2.symm.trans (z _ ⟨w, rfl⟩))⟩
  exact NoZeroDivisors.to_isDomain _

end Frame

end RamanujanBound.Tube
