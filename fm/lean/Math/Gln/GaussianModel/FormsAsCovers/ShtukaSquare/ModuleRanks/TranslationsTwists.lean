import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Modules
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.PresentedSheaves
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.Cokernel
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.MatrixAsOperator
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Geometry

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Submodule FormsAsCovers.Blur.True Image
open Grand.Variety (ev od late map_ev map_oddEmbedding)
open scoped ENNReal NNReal
section
variable {R Λ Ω ι : Type} [Sections R] [Ring Λ] {Y : Space R} {d k : ℕ} {𝓡 𝓡' : Graded ℚ R} {N : SubquotientModule₂ ℚ R Λ} {G : Gauge Λ} {𝒢 : Finset ℚ} {m : ℝ≥0}

structure Symmetry (Y : Space R) (d : ℕ) where
  (hom inv : R →ₒ R)
  c : ℚ
  pos : 0 < c
  left (s : R) : inv (hom s) = s
  right (s : R) : hom (inv s) = s
  const {s : R} : hom s ∈ consts R ↔ s ∈ consts R
  mem {s : R} {a : ℝ} : hom s ∈ sec R a ↔ s ∈ sec R (c * a)
  len {ι : Type} [Fintype ι] (s : ι → R) (t : ι → ℝ) : Y.G (⨆ i, Y.im (hom (s i)) (t i)) ⊥ = .ofReal (c ^ d)⁻¹ * Y.G (⨆ i, Y.im (s i) (c * t i)) ⊥

abbrev SubquotientModule₂.twist (N : SubquotientModule₂ ℚ R Λ) (e : ℚ) : SubquotientModule₂ ℚ R Λ := N.along (· - e) id

theorem Graded.maps_twist (𝓡 : Graded ℚ R) (e : ℚ) : 𝓡.Maps 𝓡 (· - e) fun _ _ => id := Graded.maps_hom (RingHom.id R) (by simp)

theorem SubquotientModule₂.Thick.twist (h : N.Thick 𝓡 G Y 𝒢 m) (e : ℚ) : (N.twist e).Thick 𝓡 G Y (𝒢.image (· + e)) m := ⟨h.pull (𝓡.maps_twist e), fun Ω _ Gen Rel t k => by
  have eq (F : Set (ℚ × (Ω → R))) : (N.twist e).span F t = N.span F (t - e) := iSup_congr fun p => by dsimp only; rw [sub_right_comm]; rfl
  rw [eq, eq, Finset.sum_image (add_left_injective e).injOn]; simp only [sub_add_eq_sub_sub_swap]; exact h.le (t - e) k⟩

namespace Symmetry
variable (σ : Symmetry Y d)

abbrev turn (N : SubquotientModule₂ ℚ R Λ) : SubquotientModule₂ ℚ R Λ := N.along (· / σ.c) σ.hom

theorem mem_rat {s a} : σ.hom s ∈ (sections R).sec (a / σ.c) ↔ s ∈ (sections R).sec a :=
  σ.mem.trans (by rw [← Rat.cast_mul, mul_div_cancel₀ _ σ.pos.ne']; rfl)

def image (F : Set (ℚ × R)) : Set (ℚ × R) := Prod.map (· / σ.c) σ.hom '' F

theorem image_subset {F} (h : F ⊆ (sections R).all) : σ.image F ⊆ (sections R).all := Set.image_subset_iff.2 fun _ m => σ.mem_rat.2 (h m)

theorem maps (h : σ.image 𝓡'.all ⊆ 𝓡.all) : 𝓡'.Maps 𝓡 (· / σ.c) fun _ _ => σ.hom :=
  Graded.maps_hom σ.hom fun {a b s} m => sub_div b a σ.c ▸ h ⟨(_, s), m, rfl⟩

theorem columns [Finite Ω] (f : ι → Ω → R) (t : ι → ℝ) : Y.G (⨆ i, (Y.Γ (t i)).map (column Y.Λ Y.Amb (σ.hom <| f i ·))) ⊥ =
    .ofReal (σ.c ^ d)⁻¹ * Y.G (⨆ i, (Y.Γ (σ.c * t i)).map (column Y.Λ Y.Amb (f i))) ⊥ := by
  classical
  have := Fintype.ofFinite Ω
  obtain _ | ne := isEmpty_or_nonempty Ω
  · simp [Subsingleton.elim (iSup _) (⊥ : Submodule Y.Λ (Ω → Y.Amb))]
  rw [len_iSup, len_iSup Y.G fun i : ι => (Y.Γ (σ.c * t i)).map _, ENNReal.mul_iSup]
  refine iSup_congr fun S => ?_
  obtain ⟨E, u, c, comm⟩ := exists_passing Ω (Set.countable_range fun p : S × Ω => f p.1 p.2)
  rw [len_pack Y.G u ne.some (fun i ω => comm _ ⟨(i, ω), rfl⟩) fun _ _ _ _ => Y.const_smul_mem (c ..),
    len_pack Y.G (u.map σ.hom.toRingHom) ne.some (f := fun (i : S) ω => σ.hom (f i ω)) (fun i ω p q => (comm _ ⟨(i, ω), rfl⟩ p q).map σ.hom)
      fun _ _ _ _ => Y.const_smul_mem (σ.const.2 (c ..))]
  rw [mul_left_comm]; congr 1
  simpa only [map_sum, map_mul] using! σ.len (fun i : S => ∑ ω, E ω ne.some * f i ω) (t ·)

theorem span [Finite Ω] {Gen Rel : Set (ℚ × (Ω → R))} (m : ∀ p ∈ Rel, ∀ ω, p.2 ω ∈ (sections R).sec p.1) (t : ℚ) :
    let φ := Prod.map (· / σ.c) fun (f : Ω → R) ω => σ.hom (f ω); let Γ (t : ℚ) := Y.Γ t
    Y.G (spanOf Γ (φ '' Gen) (t / σ.c)) (spanOf Γ (φ '' Rel) (t / σ.c)) = .ofReal (σ.c ^ d)⁻¹ * Y.G (spanOf Γ Gen t) (spanOf Γ Rel t) := by
  intro φ Γ
  have := Fintype.ofFinite Ω
  have key (F) : Y.G (spanOf Γ (φ '' F) (t / σ.c)) ⊥ = .ofReal (σ.c ^ d)⁻¹ * Y.G (spanOf Γ F t) ⊥ := by
    have := σ.columns (fun p : F => p.1.2) fun p => (t / σ.c - p.1.1 / σ.c : ℚ)
    simp only [← Rat.cast_mul, mul_sub, mul_div_cancel₀ _ σ.pos.ne'] at this
    rwa [spanOf, spanOf, iSup_image, iSup_subtype', iSup_subtype']
  have fin : Y.G (spanOf Γ Rel t) ⊥ ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := Y.G (.pi .univ fun _ : Ω => Y.Γ t) (.pi .univ fun _ => ⊥)) (by rw [Gauge.pi]; exact ENNReal.sum_ne_top.2 fun _ _ => Y.finite _) (Y.G.mono ?_ (by simp))
    exact iSup₂_le fun p i => map_le_iff_le_comap.2 fun ξ x ω _ => by simpa using Y.smul_mem (m p i ω) x
  have := key (Rel ∪ Gen)
  rw [Set.image_union, spanOf, spanOf, iSup_union, iSup_union, Gauge.sup_left, Gauge.sup_left, sup_bot_eq, sup_bot_eq, mul_add] at this
  exact (ENNReal.add_right_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin)).1 ((congrArg (· + _) (key Rel).symm).trans this)

theorem thick (h : N.Thick 𝓡 G Y 𝒢 m) (le : 𝓡' ≤ sections R) (sub : σ.image 𝓡'.all ⊆ 𝓡.all) :
    (σ.turn N).Thick 𝓡' G Y (𝒢.image (· * σ.c)) (m * Real.toNNReal (σ.c ^ d)⁻¹) := ⟨h.pull (σ.maps sub), fun Ω _ Gen Rel t k => by
  let φ := Prod.map (· / σ.c) fun (f : Ω → R) ω => σ.hom (f ω)
  have eq (F) : (σ.turn N).span F t = N.span (φ '' F) (t / σ.c) := by
    rw [SubquotientModule₂.span, SubquotientModule₂.span, iSup_image]; exact iSup_congr fun p => by dsimp only; rw [sub_div]; rfl
  rw [eq, eq, Finset.sum_image (mul_left_injective₀ σ.pos.ne').injOn, ENNReal.coe_mul, mul_assoc, Finset.mul_sum]
  refine (h.le _ ?_).trans (congrArg (_ * ·) (Finset.sum_congr rfl fun g _ => ?_)).le
  · rw [← Set.image_union]; exact Set.forall_mem_image.2 fun p i ω => sub ⟨(_, _), k p i ω, rfl⟩
  have := σ.span (Gen := Gen) (fun p i ω => le _ (k p (.inr i) ω)) (t - g * σ.c)
  rwa [sub_div, mul_div_cancel_right₀ _ σ.pos.ne'] at this⟩

def onConsts : consts R ≃+* consts R where
  toFun c := ⟨_, σ.const.2 c.2⟩
  invFun c := ⟨σ.inv c, σ.const.1 (by rw [σ.right]; exact c.2)⟩
  left_inv _ := Subtype.ext (σ.left _)
  right_inv _ := Subtype.ext (σ.right _)
  map_mul' _ _ := Subtype.ext (map_mul σ.hom ..)
  map_add' _ _ := Subtype.ext (map_add σ.hom ..)

abbrev pull (P : Presentation R Λ k) : Presentation R Λ k :=
  { P with
    const := P.const.comp σ.onConsts.toRingHom
    deg r := σ.c * P.deg r
    q r i := σ.inv (P.q r i)
    mem r i := by rw [Rat.cast_mul, ← σ.mem, σ.right]; exact P.mem r i }

abbrev model (π : ℚ → ℚ → R → consts R) (a b : ℚ) (s : R) : consts R := σ.onConsts.symm (π (a / σ.c) (b / σ.c) (σ.hom s))

theorem turn_sheaf (P : Presentation R Λ k) (π) : σ.turn (P.sheaf π) = (σ.pull P).sheaf (σ.model π) := by
  refine congrArg₂ (SubquotientModule₂.mk P.W · ⊤ ·) (by funext a b s; simp [map_ev]) (funext fun t => iSup_congr fun r => ?_)
  rw [← σ.onConsts.surjective.iSup_comp]
  refine iSup_congr fun c => iSup_congr_Prop (OpHom.lies_iff σ.hom) fun _ => ?_
  simp [map_oddEmbedding, σ.right, sub_div, σ.pos.ne']

end Symmetry

namespace Presentation
variable (P : Presentation R Λ k) {a : ℚ} {θ : R} (mem : θ ∈ sec R a)

abbrev cut : Presentation R Λ (k + 1) :=
  { W := P.W, const := P.const
    deg := Fin.cons a P.deg
    q := Fin.cons (fun _ => θ) fun r => Fin.cons 0 (P.q r)
    mem := Fin.cases (fun _ => mem) fun r => Fin.cases (zero_mem _) (P.mem r)
    rel := Fin.cons ⊤ fun r => (P.rel r).map (.pi (Fin.cons 0 .proj)) }

theorem cut_sheaf (scalar : ev θ = od θ) (π) : (P.sheaf π).cut {(a, θ)} = (P.cut mem).sheaf π := by
  refine congrArg (SubquotientModule₂.mk P.W _ ⊤) (funext fun t => ?_)
  rw [Pi.sup_apply, SubquotientModule₂.ideal_singleton, sup_comm]
  refine .symm (((finSuccEquiv k).symm.iSup_comp.symm.trans (iSup_option _)).trans (congrArg₂ _ (le_antisymm ?_ ?_) (iSup_congr fun r => iSup_congr fun c => iSup_congr fun _ => ?_)))
  · refine iSup₂_le fun c _ => map_le_iff_le_comap.2 fun w _ => ?_
    rw [mem_comap, LinearMap.sum_apply]; exact sum_mem fun i _ => ⟨P.const c (w i), trivial, by simp [scalar]⟩
  · rintro _ ⟨w, -, rfl⟩
    refine mem_iSup_of_mem 1 (mem_iSup_of_mem ⟨∅, by simp⟩ ⟨Fin.cons w 0, trivial, by simp [Fin.sum_univ_succ, scalar]⟩)
  simp only [finSuccEquiv_symm_some, Fin.cons_succ, ← map_comp]
  exact congrArg (map · _) (LinearMap.ext fun w => by simp [Fin.sum_univ_succ])

variable {P} {A : Set R} {Θ Θ' : ℝ → R} {ε ε' : ℝ}

theorem IsFixed.cut (h : P.IsFixed A Θ ε) (pos : 0 ≤ ε) (zero : 0 ∈ A) (one : 1 ∈ A) (mem : Θ a ∈ sec R a) : (P.cut mem).IsFixed A Θ ε :=
  Fin.cases ⟨0, le_rfl, by simpa, 1, (sections R).one_mem, isUnit_one, fun _ => ⟨1, one, by simpa⟩⟩ fun r =>
    let ⟨w, p, l, σ, m, u, e⟩ := h r; ⟨w, p, l, σ, m, u, Fin.cases ⟨0, zero, by simpa⟩ e⟩

theorem IsFixed.pull (h : P.IsFixed A Θ ε) (σ : Symmetry Y d) (keeps : A.MapsTo σ.inv A) (theta : ∀ t : ℚ, σ.inv (Θ t) = Θ' (σ.c * t)) (l : ε ≤ ε') (l' : σ.c * ε ≤ ε') :
    (σ.pull P).IsFixed A Θ' ε' := fun r => by
  obtain ⟨w, p, le, s, m, u, e⟩ := h r
  have := σ.pos
  refine ⟨σ.c * w, by positivity, by grw [Rat.cast_mul, le, l'], σ.inv s, by rwa [Rat.cast_mul, ← σ.mem, σ.right], u.map _, fun i => ?_⟩
  obtain ⟨a, m, e⟩ := e i
  refine ⟨_, keeps m, le_of_eq_of_le (.trans (congrArg _ ?_) (Hall.norm_act σ.inv.toRingHom _)) (e.trans l)⟩
  have := theta (P.deg r - w)
  push_cast at this
  change _ = σ.inv _
  simp [this, mul_sub, map_ev, map_oddEmbedding]

end Presentation
end

variable {K : Type} [OpField K] {d : ℕ} [NeZero d] (X : Polarised K Unit d)

theorem map_const {γ : X.F →ₒ X.F} (h : IsAuto K γ) {s : X.Lim} (m : s ∈ consts X.Lim) : UltraPower.map late γ s ∈ consts X.Lim := by
  obtain ⟨c, rfl⟩ := m
  obtain ⟨c, rfl⟩ := UltraPower.mk_surjective late c
  obtain ⟨ψ, e⟩ := h.const
  exact ⟨.mk late (ψ <| c ·), (Grand.Variety.emb_mk _).trans (by erw [Grand.Variety.emb_mk, UltraPower.map_mk]; simp only [e])⟩

def symmetry {γ γ' : X.F →ₒ X.F} {c c' : ℚ} {p : 0 < c} {p' : 0 < c'} {h : IsAuto K γ} {h' : IsAuto K γ'} (above : X.tower.Above (X.tower.map h p))
    (above' : X.tower.Above (X.tower.map h' p')) (inv : c' * c = 1) (e : ∀ s, γ' (γ s) = s) : Symmetry X.geometry.toSpace d :=
  have left (s : X.Lim) : UltraPower.map late γ' (UltraPower.map late γ s) = s := by
    obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s; simp only [UltraPower.map_mk, e]
  have smul (c : ℚ) (a : ℝ) : c • Function.const Unit a = Function.const Unit (c * a) := funext fun _ => Rat.smul_def ..
  have cancel (a : ℝ) : c' * (c * a) = a := by rw [← mul_assoc, ← Rat.cast_mul, inv]; simp
  { hom := UltraPower.map late γ, inv := UltraPower.map late γ', c, pos := p, left
    right s := (UltraPower.map late γ').isometry.injective (left _)
    const {s} := ⟨fun m => left s ▸ map_const X h' m, map_const X h⟩
    mem {s a} := by
      refine ⟨fun m => ?_, fun m => Set.mem_of_eq_of_mem (termwise_const γ s).symm (Tower.termwise_mem (fun _ => above) (by rwa [smul]))⟩
      rw [← left s, ← termwise_const γ']; exact Tower.termwise_mem (fun _ => above') (by rwa [smul, cancel])
    len {ι _} s t := by
      have key {γ c p h} (above : X.tower.Above (X.tower.map (γ := γ) (c := c) h p)) (s : ι → X.Lim) (t : ι → ℝ) :
          X.geometry.G (⨆ i, X.geometry.im (UltraPower.map late γ (s i)) (t i)) ⊥ ≤ .ofReal (c ^ d)⁻¹ * X.geometry.G (⨆ i, X.geometry.im (s i) (c * t i)) ⊥ := by
        have := Tower.Rk_termwise (fun _ => above) s (Empty.elim) (Function.const Unit <| t ·) Empty.elim
        simp only [termwise_const, smul, Tower.image, iSup_of_empty, Fintype.card_unit, mul_one, div_mul_cancel_left₀ X.tower.v_pos.ne'] at this
        exact this
      refine (key above s t).antisymm ?_
      have := key above' (UltraPower.map late γ <| s ·) (c * t ·)
      simp only [left, cancel] at this
      grw [this, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_inv_rev, ← mul_pow, ← Rat.cast_mul, inv]; simp }

end FormsAsCovers.Blur.ModuleRanks
