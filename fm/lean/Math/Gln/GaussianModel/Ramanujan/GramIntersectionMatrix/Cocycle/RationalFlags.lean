import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Cocycle.Duality
import Gln.GaussianModel.Ramanujan.Lattice.Rational
import Gln.GaussianModel.Ramanujan.Primitive.LatticeCount

noncomputable section
namespace RamanujanBound.Gram.Cocycle
open Matrix Tube Module Submodule
variable (F : Local) {k : Type} [Field k] {n m r r' a b : ℕ} {I : Finset (Fin (m + 1))}

theorem card_above (V : Submodule F.𝔽 (Fin n → F.𝔽)) (h : finrank F.𝔽 V + b = n) (j : ℕ) :
    {V' | V ≤ V' ∧ finrank F.𝔽 V' = finrank F.𝔽 V + j}.ncard = qBinom F.q b j := by
  let L := Lat.ofSub F.O (κ := F.𝔽) (1 : GL (Fin n) F.K)
  rw [← Lat.card_between_eq_qBinom (A := L V) (d := b) (j := j) Lat.ofSub_le Lat.le_ofSub (by simp [L]; omega) rfl, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun V _ => L V) (fun V' h => Lat.mem_between.2 ⟨Lat.ofSub_le_ofSub.2 h.1, Lat.ofSub_le, by simp [L, h.2, add_assoc]⟩)
    (fun _ _ _ _ => Lat.ofSub_inj.1) fun A h => ?_
  obtain ⟨l, l', e⟩ := Lat.mem_between.1 h
  obtain ⟨V', rfl⟩ := Lat.exists_ofSub F.𝔽 (Lat.le_ofSub.trans l) l'
  exact ⟨V', ⟨Lat.ofSub_le_ofSub.1 l, by simp [L] at e; omega⟩, rfl⟩

variable (k n a) in
def flags : Set (Submodule k (Fin n → k) × Submodule k (Fin n → k)) := {V | finrank k V.1 = a ∧ V.1 ≤ V.2 ∧ finrank k V.2 = finrank k V.1 + 1}

theorem card_flags (h : a + b = n) : (flags F.𝔽 n a).ncard = qBinom F.q n a * qBinom F.q b 1 := by
  let S := {V : Submodule F.𝔽 (Fin n → F.𝔽) | finrank F.𝔽 V = a}
  have := Fintype.ofFinite S
  have e : flags F.𝔽 n a ≃ Σ V : S, {V' | V.1 ≤ V' ∧ finrank F.𝔽 V' = finrank F.𝔽 V.1 + 1} :=
    ⟨fun V => ⟨⟨_, V.2.1⟩, _, V.2.2⟩, fun V => ⟨(V.1, V.2), V.1.2, V.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  have c : S.ncard = qBinom F.q n a := by simpa using card_above F (n := n) (b := n) ⊥ (by simp) a
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sigma, ← c, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact Finset.sum_const_nat fun V _ => card_above F V.1 (V.2.symm ▸ h) 1

theorem keeps_iff_eq {A B : GL (Fin (m + 1)) k} : Keeps I (A⁻¹ * B).1 ↔ colSpan A.1 I = colSpan B.1 I :=
  keeps_iff_colSpan.trans ⟨fun h => .symm <| eq_of_le_of_finrank_eq (span_le.2 (Set.forall_mem_image.2 h)) (by rw [finrank_colSpan, finrank_colSpan]),
    fun e j m => e ▸ subset_span ⟨j, m, rfl⟩⟩

theorem range_flag (zero : 0 ∉ I) : Set.range (fun A : GL _ k => (colSpan A.1 I, colSpan A.1 (insert 0 I))) = flags k (m + 1) I.card := by
  refine subset_antisymm (Set.range_subset_iff.2 fun A => ⟨finrank_colSpan A, span_mono (Set.image_mono (by simp)), ?_⟩) fun ⟨V, V'⟩ ⟨d, l, d'⟩ => ?_
  · rw [finrank_colSpan, finrank_colSpan, Finset.card_insert_of_notMem zero]
  dsimp only at d l d'
  have step {V V' : Submodule k (Fin (m + 1) → k)} (l : V ≤ V') (J : Finset (Fin (m + 1))) (e : finrank k V' = finrank k V + J.card) :
      ∃ f : Fin (m + 1) → _, V ⊔ span k (f '' J) = V' := by
    obtain ⟨C, d, rfl⟩ := IsModularLattice.exists_disjoint_and_sup_eq l
    have := finrank_sup_add_finrank_inf_eq V C
    rw [d.eq_bot, finrank_bot] at this
    let B := (finBasisOfFinrankEq k C (by omega)).reindex J.equivFin.symm
    refine ⟨fun j => if h : j ∈ J then B ⟨j, h⟩ else 0, congrArg _ (.trans ?_ C.map_subtype_top)⟩
    rw [← B.span_eq, map_span, ← Set.range_comp, Set.image_eq_range]
    simp [Function.comp_def]
  obtain ⟨f, hf⟩ := step (bot_le (a := V)) I (by simpa)
  obtain ⟨g, hg⟩ := step l {0} d'
  obtain ⟨h, hh⟩ := step (le_top (a := V')) (insert 0 I)ᶜ (by rw [d', d, ← Finset.card_insert_of_notMem zero, Finset.card_add_card_compl]; simp)
  obtain ⟨M, col⟩ : ∃ M : Matrix _ _ k, ∀ j, M.col j = if j ∈ I then f j else if j = 0 then g j else h j := ⟨(of _)ᵀ, fun _ => rfl⟩
  have e : colSpan M I = V := by rw [← hf, bot_sup_eq, colSpan, Set.image_congr (g := f) (by simp +contextual [col])]
  have e' : colSpan M (insert 0 I) = V' := by
    rw [colSpan, Finset.coe_insert, Set.image_insert_eq, span_insert, ← colSpan, e, sup_comm, ← hg]
    simp [col, zero]
  obtain ⟨A, q⟩ : IsUnit M := mulVec_surjective_iff_isUnit.1 <| M.mulVecLin.range_eq_top.1 <| by
    rw [range_mulVecLin, eq_top_iff, ← hh, ← e']
    exact sup_le (span_mono (Set.image_subset_range ..)) (span_mono (Set.image_subset_iff.2 fun j m => ⟨j, by simp at m; simp [col, m]⟩))
  exact ⟨A, by simp only [q, e, e']⟩

theorem ncard_range_eq {α β γ : Type} {f : α → β} {g : α → γ} (h : ∀ x y, f x = f y ↔ g x = g y) : (Set.range f).ncard = (Set.range g).ncard :=
  Nat.card_congr ((Setoid.quotientKerEquivRange f).symm.trans ((Quotient.congrRight h).trans (Setoid.quotientKerEquivRange g)))

variable [Algebra F.𝔽 k]

theorem finrank_extend (V : Submodule F.𝔽 (Fin n → F.𝔽)) : finrank k (span k ((algebraMap F.𝔽 k ∘ ·) '' (V : Set (Fin n → F.𝔽)))) = finrank F.𝔽 V := by
  let B := finBasis F.𝔽 V
  have := finrank_span_eq_card ((linearIndependent_algebraMap_comp_iff (S := k)).2 (B.linearIndependent.map' _ V.ker_subtype))
  rw [Fintype.card_fin] at this
  refine .trans (congrArg (fun V : Submodule k _ => finrank k V) ?_) this
  conv_lhs => rw [← V.map_subtype_top, ← B.span_eq, map_span]
  change span k (Submodule.map ((Algebra.linearMap F.𝔽 k).compLeft (Fin n)) _ : Set (Fin n → k)) = _
  rw [map_span, span_span_of_tower, ← Set.range_comp, ← Set.range_comp]
  rfl

variable [IsAlgClosed k]

theorem exists_rational {A : GL (Fin (m + 1)) k} (zero : 0 ∉ I) (h : Keeps I (A⁻¹.1 * A.1.map (· ^ F.q))) (h' : Keeps (insert 0 I) (A⁻¹.1 * A.1.map (· ^ F.q))) :
    ∃ G : GL _ F.𝔽, Keeps I (A⁻¹ * G.map (algebraMap _ k)).1 ∧ Keeps (insert 0 I) (A⁻¹ * G.map (algebraMap _ k)).1 := by
  let V (J) := ((colSpan A.1 J).restrictScalars F.𝔽).comap ((Algebra.linearMap F.𝔽 k).compLeft (Fin (m + 1)))
  have dim {J} (h : Keeps J (A⁻¹.1 * A.1.map (· ^ F.q))) : finrank F.𝔽 (V J) = J.card := by
    obtain ⟨σ, e, -⟩ := Frame.exists_ringHom (k := k) F dvd_rfl
    obtain ⟨W, q⟩ := F.exists_subspace (U := colSpan A.1 J) fun v m => by
      rw [(keeps_iff_eq (B := A.map σ)).1 (e ▸ h : Keeps J (A⁻¹.1 * A.1.map σ)), show v ^ F.q = σ ∘ v from e ▸ rfl]
      exact comp_mem_colSpan σ (finrank_colSpan A).le (fun j m => ⟨_, subset_span ⟨j, m, rfl⟩, rfl⟩) m
    rw [← finrank_extend F (k := k), ← finrank_colSpan A]
    refine congrArg (fun V : Submodule k _ => finrank k V) (le_antisymm (span_le.2 (Set.forall_mem_image.2 fun _ => id)) ?_)
    exact q.ge.trans (span_mono (Set.image_mono fun v m => q.le (subset_span ⟨v, m, rfl⟩)))
  obtain ⟨G, e⟩ := (range_flag (k := F.𝔽) zero).ge (show (V I, V (insert 0 I)) ∈ _ from
    ⟨dim h, fun _ m => span_mono (R := k) (Set.image_mono (by simp)) m, by rw [dim h, dim h', Finset.card_insert_of_notMem zero]⟩)
  rw [Prod.mk.injEq] at e
  exact ⟨G, keeps_iff_colSpan.2 fun j m => e.1.le (subset_span ⟨j, m, rfl⟩), keeps_iff_colSpan.2 fun j m => e.2.le (subset_span ⟨j, m, rfl⟩)⟩

theorem card_zeros [IsFrobenius k r] [IsFrobenius k r'] (hq : r * r' = F.q) (zero : 0 ∉ I) (hb : I.card + b = m) {Y : Type} {pt : Frame k r r' I → Y}
    (same : ∀ w w', pt w = pt w' ↔ w.Same w') : (pt '' {w | slope w zero = 0}).ncard = qBinom F.q (m + 1) I.card * qBinom F.q (b + 1) 1 := by
  have fixed {r r'} [IsFrobenius k r] [IsFrobenius k r'] (hq : r * r' = F.q) (G : GL (Fin (m + 1)) F.𝔽) : frobeniusGL r' (frobeniusGL r (G.map (algebraMap _ k))) = G.map (algebraMap _ k) := by
    ext i j
    simpa [← pow_mul, hq, -Local.pow_q] using congr(algebraMap _ k $(F.pow_q (G.1 i j)))
  have one {J} {A B : GL (Fin (m + 1)) k} (e : B = A) : Keeps J (A⁻¹ * B).1 := by rw [e, inv_mul_cancel]; exact .one
  let f (G : GL (Fin (m + 1)) F.𝔽) : Frame k r r' I := ⟨G.map (algebraMap _ k), frobeniusGL r (G.map (algebraMap _ k)), one rfl, one (fixed hq G)⟩
  rw [← card_flags F (by omega), ← range_flag zero, ← ncard_range_eq (f := pt ∘ f) fun G H => ?_]
  · congr 1
    refine subset_antisymm ?_ (Set.range_subset_iff.2 fun G => ⟨f G, slope_eq_zero.2 ⟨one (congrArg (frobeniusGL r) (fixed hq G)), one (fixed hq G)⟩, rfl⟩)
    rintro _ ⟨w, z, rfl⟩
    obtain ⟨h, h'⟩ := slope_eq_zero.1 z
    have e : (frobeniusGL r' (frobeniusGL r w.A)).1 = w.A.1.map (· ^ F.q) := by ext; simp [← pow_mul, hq]
    obtain ⟨G, s⟩ := exists_rational F (A := w.A) zero (e ▸ keeps_of_mul (A := w.A⁻¹ * frobeniusGL r' (frobeniusGL r w.A)) (keeps_low w) (keeps_pow (r := r') h)
      (keeps_pow (r := r') (keeps_pow (r := r) (keeps_low w))) (by simp [low, turn, mul_assoc])) (e ▸ h')
    exact ⟨G, ((same w (f G)).2 (same_iff.2 s)).symm⟩
  · simp only [Function.comp, same, same_iff, f, ← map_inv, ← map_mul, Prod.mk.injEq, ← keeps_iff_eq, Keeps, GeneralLinearGroup.map_apply, map_eq_zero]
end RamanujanBound.Gram.Cocycle
