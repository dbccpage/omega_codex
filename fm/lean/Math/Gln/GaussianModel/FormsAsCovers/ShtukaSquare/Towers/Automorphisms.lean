import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.StructureModule

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
variable {K F J ι ι' σ : Type} [OpField K] [OpField F] [Consts K F] [Fintype σ] [Fintype ι] [Fintype ι'] {d : ℕ} {γ : F →ₒ F} {c : ℚ} {A B : Set F} {δ r : ℝ}

variable (K) in
structure IsAuto (γ : F →ₒ F) : Prop where
  const : ∃ ψ : K →+* K, ∀ a, γ (emb K F a) = emb K F (ψ a)
  inv : ∃ (γ' : F →+* F) (ψ : K →+* K), (∀ a, γ' (emb K F a) = emb K F (ψ a)) ∧ ∀ s, γ' (γ s) = s

theorem IsAuto.excess_eq (h : IsAuto K γ) (A B : Set F) : excess K r (γ '' A) (γ '' B) = excess K r A B := by
  obtain ⟨⟨ψ, a⟩, γ', ψ', b, e⟩ := h
  exact (excess_image_le ψ γ.toRingHom a A B).antisymm (by simpa [image_image, e] using excess_image_le (Λ := r) ψ' γ' b (γ '' A) (γ '' B))

theorem Close.map (h : IsAuto K γ) (k : Close K δ r A B) : Close K δ r (γ '' A) (γ '' B) := by
  obtain ⟨p, y, n, l⟩ := k
  obtain ⟨ψ, e⟩ := h.const
  have semi (a : K) (x : F) : (γ : F →+ F) (MulOpposite.op a • x) = MulOpposite.op (ψ a) • (γ : F →+ F) x := by simp [e]
  refine ⟨p, γ y, by simpa, le_trans (Rk_image_le ψ (γ : F →+ F) semi A fun x m => ?_) l⟩
  obtain ⟨a, i, b, j, rfl⟩ := Submodule.mem_sup.1 m
  rw [map_add]; exact Submodule.add_mem_sup (map_mem_span ψ _ semi i) (map_dvd γ j)

theorem IsScalar.map {F' : Type} [OpField F'] {s : F} (h : IsScalar s) (γ : F →ₒ F') : IsScalar (γ s) := ⟨h.1.map γ, fun g => by rw [← map_smul, h.2]⟩

omit [Fintype σ] in
theorem pos_smul (p : 0 < c) {t : σ → ℚ} : Pos (c • t) ↔ Pos t := forall_congr' fun _ => mul_pos_iff_of_pos_left p

theorem exists_termwise (γ : ℕ → F →ₒ F) : ∃ φ : UltraPower F late →ₒ UltraPower F late, ∀ s, φ (.mk late s) = .mk late fun n => γ n (s n) := by
  obtain ⟨f, e⟩ : ∃ f : (ℕ → F) →+* ℕ → F, ∀ s, f s = fun n => γ n (s n) := ⟨RingHom.pi fun n => (γ n).toRingHom.comp (Pi.evalRingHom _ n), fun _ => rfl⟩
  simp only [← e]
  refine OpHom.exists_extension (i := UltraPower.mk (F := F) late) (UltraPower.mk_surjective late).denseRange (fun g s => (UltraPower.smul_mk late g s).symm)
    ((UltraPower.mk late).comp f) (fun g s => ?_) fun s => ?_
  · rw [RingHom.comp_apply, RingHom.comp_apply, UltraPower.smul_mk, e, e]; exact congrArg _ (funext fun n => map_smul (γ n) g (s n))
  · exact tendsto_nhds_unique (UltraPower.tendsto_rank late (f s)) (by simpa [e] using UltraPower.tendsto_rank late s)

def termwise (γ : ℕ → F →ₒ F) : UltraPower F late →ₒ UltraPower F late := (exists_termwise γ).choose
theorem termwise_mk (γ : ℕ → F →ₒ F) (s) : termwise γ (.mk late s) = .mk late fun n => γ n (s n) := (exists_termwise γ).choose_spec s
theorem termwise_const (γ : F →ₒ F) (s) : termwise (fun _ => γ) s = UltraPower.map late γ s := by
  obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s; rw [termwise_mk, UltraPower.map_mk]

namespace Tower
def map {U : Ultrafilter J} (X : Tower K F U σ d) (h : IsAuto K γ) (p : 0 < c) : Tower K F U σ d where
  pad t i := γ '' X.pad (c • t) i
  finite _ _ := (X.finite ..).image _
  empty n i := by rw [X.empty (mt (pos_smul p).1 n), image_empty]
  κ := X.κ
  κ_pos := X.κ_pos
  v := X.v * c ^ (d * Fintype.card σ)
  v_pos := mul_pos X.v_pos (by positivity)
  stable z Λ q := by rw [mul_assoc, ← monomial_smul]; exact (X.stable ((pos_smul p).2 z) Λ q).congr fun i => by rw [← h.excess_eq, image_empty]
  mul a t q := (X.mul ((pos_smul p).2 a) ((pos_smul p).2 t) q).mono fun n k => k.mono fun i k => by
    rw [← h.excess_eq, image_tens] at k; simpa only [image_image, map_oddEmbedding, smul_add] using k
  scalars a := γ '' X.scalars (c • a)
  scalar := by rintro _ _ ⟨s, m, rfl⟩; exact (X.scalar m).map γ
  smul := by
    rintro a t _ z ⟨s, m, rfl⟩
    exact (X.smul ((pos_smul p).2 z) m).mono fun i l => by simpa only [image_image, map_mul, smul_add] using image_mono (f := γ) l
  generate {a t u} x z q l := by
    rw [mul_assoc, ← monomial_smul, smul_add] at l
    obtain ⟨C, s, f, k⟩ := X.generate ((pos_smul p).2 x) ((pos_smul p).2 z) q l
    exact ⟨_, image_mono s, f.image _, fun b l => (k b l).mono fun i k => by rwa [← h.excess_eq, image_empty, image_mul] at k⟩

local notation "R" => UltraPower F late
variable {X X' : Tower K F late σ d} [NeZero d]
variable [Serves K F] [Nonempty σ]
theorem Rk_termwise {γ : ℕ → F →ₒ F} {h : ∀ n, IsAuto K (γ n)} {p : 0 < c} (above : ∀ n, X.Above (X'.map (h n) p)) (s : ι → R) (s' : ι' → R) (t t') :
    Rk (X.image (termwise γ <| s ·) t) (X.image (termwise γ <| s' ·) t') ≤
      .ofReal (X.v / (X'.v * c ^ (d * Fintype.card σ))) * Rk (X'.image s (c • t ·)) (X'.image s' (c • t' ·)) := by
  have v : 0 ≤ X.v / (X'.v * c ^ (d * Fintype.card σ)) := (div_pos X.v_pos (X'.map (h 0) p).v_pos).le
  have one {α : Type} [Fintype α] (s : R) (t) (g : α → R) (a) : Rk (X.im (termwise γ s) t) (X.image (termwise γ <| g ·) a) ≤
      .ofReal (X.v / (X'.v * c ^ (d * Fintype.card σ))) * Rk (X'.im s (c • t)) (X'.image g (c • a ·)) := by
    obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s
    obtain ⟨g, rfl⟩ := (UltraPower.mk_surjective (F := F) late).comp_left g
    simp only [comp_def, termwise_mk]
    rw [← image_unit, ← image_unit]
    obtain ⟨r, z, e⟩ : ∃ r ≥ 0, ENNReal.ofReal r = Rk (X'.image (fun _ : Unit => .mk late s) fun _ => c • t) (X'.image (fun j => .mk late (g j)) (c • a ·)) :=
      ⟨_, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (Rk_ne_top (X'.fg_image ..) _)⟩
    rw [← e, ← ENNReal.ofReal_mul v]
    refine (X.Rk_le_iff (mul_nonneg v z)).2 fun ε p => ?_
    obtain ⟨η, q, l⟩ := exists_pos_mul_lt p (X.v / (X'.v * c ^ (d * Fintype.card σ)) + 2)
    refine ((X'.Rk_le_iff z).1 e.ge η q).mono fun n k => ?_
    simp only [row.eq_1 (ι := Unit), iUnion_const] at k ⊢
    refine ((above n).close (δ := η) (r := r + η) (by positivity) (k.mono fun i k => ?_) q).mono fun i k =>
      k.weaken (by nlinarith) (mul_le_mul_of_nonneg_left (by dsimp only [map]; linarith) (by simp))
    simpa only [row, image_iUnion, image_tens, image_singleton, approx_smul, map] using k.map (h n)
  rw [← one_mul (Rk (X.image _ t) _)]
  refine gauge_compare fun j S => ?_
  simpa only [one_mul, image, iSup_sum, Sum.elim_inl, Sum.elim_inr, iSup_subtype, Finset.sup_eq_iSup] using
    one (s j) (t j) (Sum.elim (fun j : S => s j) s') (Sum.elim (fun j : S => t j) t')

theorem Above.Rk_le (h : X.Above X') (s : ι → R) (s' : ι' → R) (t t') : Rk (X.image s t) (X.image s' t') ≤ .ofReal (X.v / X'.v) * Rk (X'.image s t) (X'.image s' t') := by
  have same (A : Set F) : OpHom.id F '' A = A := image_id A
  have eq : ∀ s : R, termwise (fun _ => .id F) s = s := (UltraPower.mk_surjective late).forall.2 (termwise_mk _)
  simpa [eq] using Rk_termwise (X := X) (X' := X') (γ := fun _ => .id F) (h := fun _ => ⟨⟨.id K, fun _ => rfl⟩, .id F, .id K, fun _ => rfl, fun _ => rfl⟩) (p := one_pos)
    (fun _ => ⟨fun p => by simpa only [map, same, one_smul] using h.terms p, fun p => by simpa only [map, same, one_smul] using h.scalars p⟩) s s' t t'

theorem Above.mem (h : X.Above X') {s : R} {a} (m : s ∈ X'.𝒜 a) : s ∈ X.𝒜 a := X.mem_𝒜.2 fun t => X.saturated_Γ _ <| by
  simpa [Rk.eq_zero (X'.mem_𝒜.1 m t)] using h.Rk_le (fun _ : Unit => s) (fun _ : Unit => 1) (fun _ => t) fun _ => a + t

theorem Above.Rk_eq (h : X.Above X') {s : ι → R} {a t} (m : ∀ j, s j ∈ X'.𝒜 (a - t j)) : Rk (X.image s t) ⊥ = .ofReal (X.v / X'.v) * Rk (X'.image s t) ⊥ := by
  refine le_antisymm (by simpa only [image.eq_1 (ι := Empty), iSup_of_empty] using h.Rk_le s Empty.elim t 0) ?_
  have l := h.Rk_le (fun _ : Unit => 1) s (fun _ => a) t
  simp only [image_unit, im_one] at l
  refine (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Rk_ne_top (X'.fg_Γ a) _))).1 (le_trans ?_ ((Rk.triangle ..).trans (add_le_add l le_rfl)))
  rw [← mul_add, Rk.add_of_le (show X'.image s t ≤ _ from iSup_le fun j => by simpa using X'.mem_𝒜.1 (m j) (t j)) bot_le, Rk_Γ, Rk_Γ,
    ← ENNReal.ofReal_mul (div_pos X.v_pos X'.v_pos).le, len, len, ← mul_assoc, div_mul_cancel₀ _ X'.v_pos.ne']

theorem termwise_mem {γ : ℕ → F →ₒ F} {h : ∀ n, IsAuto K (γ n)} {p : 0 < c} (above : ∀ n, X.Above (X'.map (h n) p)) {s : R} {a} (m : s ∈ X'.𝒜 (c • a)) :
    termwise γ s ∈ X.𝒜 a := X.mem_𝒜.2 fun t => X.saturated_Γ _ <| by
  simpa [Rk.eq_zero (X'.mem_𝒜.1 m (c • t))] using Rk_termwise above (fun _ : Unit => s) (fun _ : Unit => 1) (fun _ => t) fun _ => a + t

end Tower
end FormsAsCovers.Blur.True
