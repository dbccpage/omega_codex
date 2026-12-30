import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.ThickModules

noncomputable section

namespace FormsAsCovers.Summit.Robustness

open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply lin_left lin_right unshared HasConsts moveConsts)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

variable {R Λ V V' ι : Type} [Sections R] [Ring Λ] [AddCommGroup V] [Module Λ V] [AddCommGroup V'] [Module Λ V'] [Fintype ι] {k n : ℕ} {G : Gauge Λ}

theorem gauge_copies (a : ι → V →ₗ[Λ] V') (b : ι → V' →ₗ[Λ] V) (sum : ∀ ξ, ∑ i, a i (b i ξ) = ξ) {A B : Submodule Λ V} {A' B' : Submodule Λ V'} (x : ∀ i, A' ≤ A.comap (b i))
    (y : ∀ i, B ≤ B'.comap (a i)) : G A' B' ≤ Fintype.card ι * G A B :=
  (G.mono_left (X' := ⨆ i, A.map (a i)) fun ξ m => sum ξ ▸ Submodule.sum_mem_iSup fun i => ⟨_, x i m, rfl⟩).trans <| (G.iSup_le_sum ..).trans <|
    (Finset.sum_le_sum fun i _ => (G.map_left ..).trans_le (G.anti_right (y i))).trans (by simp)

theorem Linked.formula {act : ℚ → ℚ → R → Module.End Λ V} {Z Rel δ T s u u' l e θ} (x : Linked G act Z Rel δ ⟨T, u, l⟩) (y : Linked G act Z Rel δ ⟨s, u, e⟩)
    (z : Linked G act Z Rel δ ⟨u, u', θ⟩) (one : act s u e * act s s 1 = act s u e) (left : ∀ j, Z j s ≤ (Z j u).comap (act s u e)) (right : ∀ j, Z j u ≤ (Z j u').comap (act u u' θ)) (j) :
    G (Rel T ⊓ ((act u u' θ * act s u e).range ⊔ Z j u').comap (act u u' θ * act T u l)) (((act u u' θ * act s u e).range ⊔ Z (!j) u').comap (act u u' θ * act T u l)) ≤ 5 * δ := by
  let A := act u u' θ * act T u l; let B := act u u' θ * act s u e
  let Y := ((Rel T).map (act T u l) ⊔ (Rel s).map (act s u e)).map (act u u' θ)
  have near : G Y (Rel u' ⊔ Z true u' ⊓ Z false u') ≤ δ + δ + δ := (G.triangle ..).trans <| add_le_add ((G.map_le ..).trans ((G.sup_le_add ..).trans (add_le_add x.defect y.defect))) <|
    (Fixed.le_of_sup G ((Submodule.map_sup ..).trans_le (sup_le_sup_left (le_sup_of_le_right (Submodule.map_le_iff_le_comap.2 (inf_le_inf (right _) (right _)))) _))).trans z.defect
  have single : G (Y ⊓ Z j u') (Z (!j) u') ≤ δ + δ + δ + δ := (Fixed.through G _ _ _).trans <| add_le_add ((G.mono_left inf_le_left).trans near) <| le_trans (Fixed.le_of_sup G fun ξ m => by
    obtain ⟨v, a, w, b, rfl⟩ := Submodule.mem_sup.1 m.2
    have b : ∀ j, w ∈ Z j u' := Bool.rec b.2 b.1
    exact Submodule.add_mem_sup ⟨a, (Submodule.add_mem_iff_left _ (b j)).1 m.1.2⟩ (b _)) (z.single j)
  rw [show 5 * δ = δ + (δ + δ + δ + δ) by ring]
  refine (Fixed.through G _ (((Rel s).map B ⊔ Z j u').comap A) _).trans (add_le_add ?_ ?_)
  · refine (G.mono_left inf_le_right).trans ((G.comap_le ..).trans ((Fixed.le_of_sup G (X' := (act s s 1).range.map B) (sup_le_sup ?_ le_sup_right)).trans ?_))
    · rw [← LinearMap.range_comp, ← Module.End.mul_eq_comp, mul_assoc, one]
    exact (G.map_left ..).trans_le (le_trans (G.anti_right (sup_le (fun ξ m => Submodule.mem_sup_left ⟨ξ, m, rfl⟩) fun _ m => Submodule.mem_sup_right (right j (left j m)))) (y.total j))
  rw [← G.map_left]
  refine le_trans (Fixed.le_of_sup G ?_) ((G.anti_right le_sup_right).trans single)
  rintro _ ⟨ξ, m, rfl⟩
  obtain ⟨_, ⟨v, a, rfl⟩, w, b, eq⟩ := Submodule.mem_sup.1 m.2
  exact Submodule.mem_sup.2 ⟨w, ⟨⟨_, Submodule.sub_mem_sup ⟨ξ, m.1.1, rfl⟩ ⟨v, a, rfl⟩, (map_sub ..).trans (sub_eq_of_eq_add' eq.symm)⟩, b⟩, _, Submodule.mem_sup_left ⟨v, rfl⟩,
    (add_comm ..).trans eq⟩

theorem mem_givenRows (M : Presentation R Λ k) {π t ξ} : ξ ∈ spans M π (givenRows M) t ↔ ξ () ∈ Layer.rel M.const π M.deg M.q (coeffs M) t := by
  have e : Layer.rel M.const π M.deg M.q (coeffs M) t = (spans M π (givenRows M) t).map (.proj ()) := by
    simp only [spans, iSup_range, Submodule.map_iSup, Row.span, ← Submodule.map_comp]; rfl
  rw [e]; exact ⟨fun m => ⟨ξ, m, rfl⟩, fun ⟨η, m, e⟩ => (funext fun _ => e : η = ξ) ▸ m⟩

abbrev flatSpan (M : Presentation R Λ k) (r : Fin k) (z : ι → Fin k → consts R) : Submodule Λ (Unit → M.W) := ⨆ i, (coeffs M r).map (.pi fun _ => lin M.const (z i))

variable {K : Type} [OpField K] {d : ℕ} [NeZero d] {X : Polarised K Unit d}

set_option maxHeartbeats 800000

theorem exists_copies {𝓡 π π' ν τ τ₁ τ₂} (h : IsModel X ν τ₁ 𝓡 π) (h' : IsModel X ((n + 1) * ν) τ₂ 𝓡 π') (l : τ ≤ τ₁) (l' : τ ≤ τ₂) : ∃ α β : Fin (n + 1) → ℚ → consts X.Lim,
    (∀ i, IntertwinesUpToDegree 𝓡 τ π π' (α i)) ∧ (∀ i, IntertwinesUpToDegree 𝓡 τ π' π (β i)) ∧ (∀ i t, Lies (range odd) (α i t).1) ∧ (∀ t, ∑ i, α i t * β i t = 1) ∧
      ∀ t ≤ τ, ∀ i j, β j t * (α i t * π t t 1) = if j = i then π t t 1 else 0 := by
  obtain ⟨T, count, corner⟩ := h'.corner; obtain ⟨T', count', lies⟩ := h'.lies
  obtain ⟨E₀, units, off⟩ : ∃ E : Fin (n + 1) → Fin (n + 1) → X.Lim, Hall.IsUnits E ∧ ∀ i j, E i j ∈ consts X.Lim ∧ Lies (T ∪ T')ᶜ (E i j) := by
    apply exists_const_units; exact count.union count'
  let E (i j) := moveConsts odd ⟨E₀ i j, (off i j).1⟩
  have mul (i j a b) : E i j * E a b = if j = a then E i b else 0 := Subtype.ext <| (map_mul od ..).symm.trans ((congrArg od (units.mul i j a b)).trans <| by split_ifs; exacts [rfl, map_zero _])
  have sum : ∑ i, E i i = 1 := Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact (map_sum od ..).symm.trans ((congrArg od units.sum).trans (map_one od)))
  have comm (i j) {a b s} (m : s ∈ 𝓡.sec (b - a)) : Commute (E i j) (π' a b s) := Subtype.ext <| Apart.comm <|
    (QuaternionForms.lies_move odd (off i j).2).apart (lies m (Nominal.lies s)) <| disjoint_left.2 (by rintro _ ⟨u, n, rfl⟩; simpa using fun k => n (.inr k))
  have norm : ‖E₀ 0 0‖ = (n + 1 : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right (by simpa using units.norm_corner (fun _ _ => .one_right _) 0)
  replace corner := (corner ⟨E₀ 0 0, (off 0 0).1⟩ (E 0 0) (Subtype.ext (by simpa using units.mul 0 0 0 0))
    (Subtype.coe_ne_coe.1 (norm_pos_iff.1 (lt_of_lt_of_eq (by positivity) norm.symm))) ((off 0 0).2.mono (by simp)) rfl).1
  rw [norm, inv_mul_cancel_left₀ (by positivity)] at corner
  have on (i j) : Lies (range odd) (E i j).1 := Grand.Variety.lies_range_odd_oddEmbedding _
  clear_value E
  obtain ⟨u, e⟩ := (h.truncate l).unique (corner.truncate l')
  let κ (t) := Units.map (moveConsts odd).toMonoidHom (u t)
  have one {a b s} (m : s ∈ 𝓡.sec (b - a)) (l : b ≤ τ) : (κ b).1 * π a b s = E 0 0 * π' a b s * (κ a).1 := Subtype.ext (by simpa only [l, ↓reduceIte] using! e (a := a) (b := b) (s := s) m)
  have on' (t) : Lies (range odd) (κ t).1.1 := Grand.Variety.lies_range_odd_oddEmbedding _
  clear_value κ
  have sub : range odd ⊆ unshared := by rintro _ ⟨u, rfl⟩; simp [unshared]
  refine ⟨fun i t => E i 0 * (κ t).1, fun i t => (κ t)⁻¹.1 * E 0 i, fun i => ⟨fun t => (lies_both (on ..) (on' t)).mono sub, fun m l => ?_⟩,
    fun i => ⟨fun t => (lies_both (lies_inv (on' t)) (on ..)).mono sub, fun m l => ?_⟩, fun i t => lies_both (on ..) (on' t), fun t => ?_, fun t l i j => ?_⟩
  · rw [mul_assoc, one m l, ← (comm i 0 m).left_comm]; simp only [← mul_assoc, mul, ↓reduceIte]
  · rw [mul_assoc, Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, one m l, mul_assoc, Units.mul_inv_cancel_left, mul_assoc, ← (comm 0 i m).eq]; simp only [← mul_assoc, mul, ↓reduceIte]
  · simp only [mul_assoc, Units.mul_inv_cancel_left, mul, ↓reduceIte, sum]
  dsimp only; rw [mul_assoc, Units.inv_mul_eq_iff_eq_mul, mul_ite, mul_assoc, one (𝓡.one_mem' t) l]
  simp only [← mul_assoc, mul, ite_mul, ↓reduceIte, zero_mul, mul_zero]

theorem Joint.Links.eventually {J : Joint X.Lim Λ k} {F ν δ τ} (h : J.Links G F ν δ) (fin : F.Finite) (low : ∀ p ∈ F, p.src ≤ τ ∧ p.tgt ≤ τ) : ∀ᶠ μ in largeModelsFilter X τ, μ.ν = ν →
    ∃ (n : ℕ) (r : ℚ → Fin k) (z : ℚ → Fin n → Fin k → consts X.Lim), (∀ t i l, Lies (range fun s => even (even s))ᶜ (z t i l).1) ∧ ∀ p ∈ F, p ∈ μ.𝓡.letters ∧
      Linked G (fun a b s => entrywise Unit (J.side true) (μ.π a b (ev s))) (fun j => spans (J.side true) μ.π (givenRows (J.side j)))
        (fun t => flatSpan (J.side true) (r t) (z t)) (.ofReal (μ.ν * δ)) p := by
  obtain ⟨μ, n, r, z, rfl, rows, off, h⟩ := h
  filter_upwards [eventually_le_tau τ, eventually_ring_of_large (fin.eventually_all.2 fun p m => Graded.eventually_mem (μ.is.le _ (h p m).1)),
    eventually_ring_of_large (eventually_all.2 fun j => eventually_all.2 fun r => eventually_all.2 fun i => Graded.eventually_mem (μ.is.le _ (rows j r i)))] with μ' top has rows' scale
  let 𝓡 := common μ.𝓡 μ'.𝓡
  obtain ⟨α, β, x, y, lies, sum, inv⟩ := exists_copies (𝓡 := 𝓡) (n := n) (τ := min μ.τ τ) (μ.is.mono fun _ => inf_le_left) (scale ▸ μ'.is.mono fun _ => inf_le_right) inf_le_left
    (inf_le_right.trans top)
  refine ⟨n + 1, r, fun t i l => α i t * z t l, fun t i l => lies_both ((lies i t).mono (by rintro _ ⟨u, rfl⟩; simp)) (off t l).1, fun p m => ⟨has p m, ?_⟩⟩
  let M := J.side true
  let a (t i) : J.W →ₗ[Λ] Unit → J.W := .pi fun _ => J.const (α i t)
  let b (t i) : (Unit → J.W) →ₗ[Λ] J.W := J.const (β i t) ∘ₗ .proj ()
  have key (t) {A B A' B'} (l : G A B ≤ .ofReal (μ.ν * δ)) (x : ∀ i, A' ≤ Submodule.comap (b t i) A) (y : ∀ i, B ≤ Submodule.comap (a t i) B') : G A' B' ≤ .ofReal (μ'.ν * δ) := by
    refine (gauge_copies (a t) (b t) (fun ξ => funext fun _ => ?_) x y).trans ?_
    · simpa [a, b] using congr(J.const $(sum t) (ξ ()))
    grw [l, scale, mul_assoc, ← Nat.cast_succ, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, Fintype.card_fin]
  have nat (j) {t} (l : t ≤ min μ.τ τ) := natural_spans (M := J.side j) (𝓡 := 𝓡) (A := givenRows (J.side j)) (fun c m => ⟨μ.full c m, μ'.full c m⟩)
    (forall_mem_range.2 fun r _ i => ⟨rows j r i, rows' j r i⟩) l
  have up (j i) {t} (l : t ≤ min μ.τ τ) {ξ} (m : ξ ∈ Layer.rel J.const μ.π J.deg (J.q j) (coeffs M) t) : a t i ξ ∈ spans M μ'.π (givenRows (J.side j)) t :=
    nat j l (x i) (fun _ => ξ) ((mem_givenRows (J.side j)).2 m)
  have into (t i) : (coeffs M (r t)).map (lin J.const (z t)) ≤ (flatSpan M (r t) fun i l => α i t * z t l).comap (a t i) :=
    Submodule.map_le_iff_le_comap.2 fun w m => Submodule.mem_iSup_of_mem i ⟨w, m, funext fun _ => (lin_left ..).symm⟩
  have back (j) {t} (l : t ≤ min μ.τ τ) : (flatSpan M (r t) fun i l => α i t * z t l) ≤ ((coeffs M (r t)).map (lin J.const (z t))).comap (b t j) :=
    iSup_le fun i => Submodule.map_le_iff_le_comap.2 fun w m => by
      have e (s) : β j t * (α i t * z t s) = if j = i then z t s else 0 := by simpa only [mul_assoc, ite_mul, (off t s).2, zero_mul] using congrArg (· * z t s) (inv t l i j)
      change J.const (β j t) (lin J.const (α i t * z t ·) w) ∈ (coeffs M (r t)).map (lin J.const (z t))
      simp only [lin_left, e]; split_ifs; exacts [⟨w, m, rfl⟩, ⟨0, zero_mem _, by simp [lin_apply]⟩]
  obtain ⟨mem, l, l', h⟩ := h p m
  replace l := le_min l (low p m).1; replace l' := le_min l' (low p m).2
  have comm (i) {t t' s} (m : s ∈ 𝓡.sec (t' - t)) (l : t' ≤ min μ.τ τ) (ξ) : J.const (μ.π t t' s) (b t i ξ) = b t' i (entrywise Unit M (μ'.π t t' s) ξ) := by
    simpa only [map_mul] using! congr(J.const $((y i).comm m l) (ξ ())).symm
  refine ⟨key p.tgt h.defect (fun i => ?_) fun i => sup_le (fun _ m => Submodule.mem_sup_left (into _ i m)) fun _ m => Submodule.mem_sup_right ⟨up _ i l' m.1, up _ i l' m.2⟩,
    fun j => key p.src (h.total j) (fun i => ?_) fun i => sup_le (fun _ m => Submodule.mem_sup_left (into _ i m)) fun _ m => Submodule.mem_sup_right (up j i l m),
    fun j => key p.tgt (h.single j) (fun i ξ m => ⟨back i l' m.1, (mem_givenRows (J.side j)).1 (nat j l' (y i) ξ m.2)⟩) fun i _ => up _ i l'⟩
  · rintro _ ⟨ξ, k, rfl⟩; exact ⟨_, back i l k, comm i (s := ev p.val) ⟨μ.full.move even mem, μ'.full.move even (has p m)⟩ l' ξ⟩
  · rintro _ ⟨ξ, rfl⟩; exact ⟨_, comm i (s := ev 1) (by rw [map_one]; exact 𝓡.one_mem' _) l ξ⟩

end FormsAsCovers.Summit.Robustness
