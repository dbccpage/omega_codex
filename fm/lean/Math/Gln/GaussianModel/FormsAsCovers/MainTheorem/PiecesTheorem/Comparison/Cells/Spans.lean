import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.SubmoduleOfSubspace

noncomputable section
namespace FormsAsCovers.Summit.Prime.Hulls
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Model Matrix Yoneda

local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K Ω R α β γ κ τ : Type} [OpField K] [OpField Ω] [Ring R] [Fintype α] [Fintype β] [Fintype γ] [Fintype κ] {E : Matrix α β K} {x : τ → Matrix α κ K} {D : α → K}

def Spans (E : Matrix α β K) (x : τ → Matrix α κ K) : Prop := ∀ D, D ᵥ* E = 0 ↔ ∀ t, D ᵥ* x t = 0

def perp (D : α → K) : Submodule Kᵐᵒᵖ (α → K) := (Mx.lin (replicateRow Unit D)).ker

theorem mem_perp {v} : v ∈ perp D ↔ D ⬝ᵥ v = 0 := ⟨(congrFun · ()), fun h => funext fun _ => h⟩

theorem img_le_perp : Mx.img E ≤ perp D ↔ D ᵥ* E = 0 := by
  classical
  exact ⟨fun h => funext fun j => by simpa [dotProduct_mulVec] using! mem_perp.1 (h ⟨Pi.single j 1, rfl⟩),
    by rintro h _ ⟨v, rfl⟩; exact mem_perp.2 ((dotProduct_mulVec ..).trans (by simp [h]))⟩

theorem closure_le_perp {N : Submodule Kᵐᵒᵖ (α → K)} : Rk.closure N ≤ perp D ↔ N ≤ perp D :=
  ⟨(Rk.le_closure N).trans, fun l => QuaternionForms.saturated_bot.comap (Mx.lin (replicateRow Unit D)) (le_zero_iff.1 ((Rk.anti_right l).trans (Rk.closure_self N).le))⟩

theorem le_img {N : Submodule Kᵐᵒᵖ (α → K)} (h : ∀ D, D ᵥ* E = 0 → N ≤ perp D) : N ≤ Mx.img E := fun v m => by
  classical
  obtain ⟨w, reg, -⟩ := Mx.regular E
  have zero : (1 - E * w) * E = 0 := by rw [Matrix.sub_mul, reg]; simp
  have : (1 - E * w) *ᵥ v = 0 := funext fun i => mem_perp.1 (h _ (congrFun zero i) m)
  exact ⟨w *ᵥ v, by rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, sub_eq_zero] at this; exact this.symm⟩

theorem img_columns [Fintype τ] (x : τ → Matrix α κ K) : Mx.img (of fun r (p : τ × κ) => x p.1 r p.2) = ⨆ t, Mx.img (x t) :=
  le_antisymm (by
    rintro _ ⟨v, rfl⟩
    exact Set.mem_of_eq_of_mem (funext fun r => (Fintype.sum_prod_type _).trans (Finset.sum_apply r _ fun t => x t *ᵥ (v ⟨t, ·⟩)).symm)
      (Submodule.sum_mem_iSup (f := fun t => x t *ᵥ (v ⟨t, ·⟩)) (p := (Mx.img <| x ·)) fun _ => ⟨_, rfl⟩))
    (iSup_le fun t => le_img fun _ h => img_le_perp.2 (funext fun k => congrFun h (t, k)))

theorem exists_img (N : Submodule Kᵐᵒᵖ (α → K)) : ∃ p : Matrix α α K, p * p = p ∧ Mx.img p = Rk.closure N := by
  obtain ⟨n, f, e⟩ := Submodule.fg_iff_exists_fin_linearMap _ _ |>.1 (Saturated.fg (Rk.closed_closure N))
  obtain ⟨E, eq⟩ := Mx.exists_lin (f ∘ₗ (LinearEquiv.piCongrRight fun _ : Fin n => (⟨⟨⟨MulOpposite.op, fun _ _ => rfl⟩, fun _ _ => rfl⟩, MulOpposite.unop, fun _ => rfl, fun _ => rfl⟩ :
    K ≃ₗ[Kᵐᵒᵖ] Kᵐᵒᵖ)).1) |>.imp fun E k => show Rk.closure N = Mx.img E from (e.symm.trans (LinearEquiv.range_comp ..).symm).trans (congrArg _ k)
  obtain ⟨w, reg, -⟩ := Mx.regular E
  exact ⟨E * w, by rw [← Matrix.mul_assoc, reg], eq ▸ le_antisymm (Mx.img_le_img.2 ⟨_, rfl⟩) (Mx.img_le_img.2 ⟨_, reg.symm⟩)⟩

theorem mem_proj {p : Matrix α α K} (h : p * p = p) {v} : v ∈ Mx.img p ↔ p *ᵥ v = v := ⟨by rintro ⟨v, rfl⟩; exact (Matrix.mulVec_mulVec ..).trans (congrArg (· *ᵥ v) h), (⟨v, ·⟩)⟩

theorem spans_iff : Spans E x ↔ Mx.img E = Rk.closure (⨆ t, Mx.img (x t)) := by
  obtain ⟨p, -, e⟩ := exists_img (⨆ t, Mx.img (x t))
  have key (D) : D ᵥ* p = 0 ↔ ∀ t, D ᵥ* x t = 0 := by simp only [← img_le_perp, e, closure_le_perp, iSup_le_iff]
  simp only [Spans, ← key, ← e]
  exact ⟨fun h => le_antisymm (le_img fun D z => img_le_perp.2 ((h D).2 z)) (le_img fun D z => img_le_perp.2 ((h D).1 z)), fun h D => by rw [← img_le_perp, h, img_le_perp]⟩

theorem Spans.rk (h : Spans E x) : Mx.rk E = mass (⨆ t, Mx.img (x t)) := by rw [← mass_img, spans_iff.1 h, mass_closure]

theorem rk_ring (φ : K →+* Ω) (E : Matrix α β K) : Mx.rk (E.map φ) = Mx.rk E := Mx.rk_map (fun a => norm_hom φ a) E

theorem mass_le {N : Submodule Ωᵐᵒᵖ (α → Ω)} (h : ∀ s : Finset τ, ∃ φ : K →+* Ω, ∀ t ∈ s, Mx.img ((x t).map φ) ≤ N) : mass (⨆ t, Mx.img (x t)) ≤ mass N := le_of_forall_lt fun _ lt => by
  obtain ⟨s, lt⟩ := exists_finite _ lt
  obtain ⟨φ, le⟩ := h s
  rw [← img_columns, mass_img, ← rk_ring φ, ← mass_img] at lt
  exact lt.trans_le (mass_mono ((img_columns fun t : s => (x t).map φ).trans_le (iSup_le fun t => le t t.2)))

theorem le_perp {N M : Submodule Kᵐᵒᵖ (α → K)} (l : N ≤ M) (e : mass M ≤ mass N) (h : N ≤ perp D) : M ≤ perp D :=
  QuaternionForms.saturated_bot.comap (Mx.lin (replicateRow Unit D)) <| le_zero_iff.1 <| (Rk.anti_right h).trans_eq <|
    ((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm ((mass_sub l).ge.trans (sub_nonpos.2 e)) ENNReal.toReal_nonneg)).resolve_right (Rk_finite _ _)

theorem Spans.map (h : Spans E x) (φ : K →+* Ω) : Spans (E.map φ) (x · |>.map φ) := fun D => by
  have le : ⨆ t, Mx.img ((x t).map φ) ≤ Mx.img (E.map φ) := iSup_le fun t => by
    obtain ⟨w, e⟩ := Mx.img_le_img.1 (le_img fun D z => img_le_perp.2 ((h D).1 z t))
    exact Mx.img_le_img.2 ⟨w.map φ, by rw [e, Matrix.map_mul]⟩
  have big := mass_le (x := x) (N := ⨆ t, Mx.img ((x t).map φ)) fun _ => ⟨φ, fun t _ => le_iSup (fun t => Mx.img ((x t).map φ)) t⟩
  rw [← h.rk, ← rk_ring φ, ← mass_img] at big
  exact ⟨fun z t => img_le_perp.1 (iSup_le_iff.1 (le.trans (img_le_perp.2 z)) t), fun z => img_le_perp.1 (le_perp le big (iSup_le fun t => img_le_perp.2 (z t)))⟩

variable {𝓡 : Subring Ω} (ψ : 𝓡 →+* K)

theorem mul_eq_of {p : Matrix α α 𝓡} {y : Matrix α β 𝓡} (idem : p * p = p) (h : ∀ D, D ᵥ* p.map 𝓡.subtype = 0 → D ᵥ* y.map 𝓡.subtype = 0) : p * y = y := by
  obtain ⟨w, e⟩ := Mx.img_le_img.1 (le_img fun D z => img_le_perp.2 (h D z))
  exact Matrix.map_injective 𝓡.subtype_injective (by beta_reduce; rw [Matrix.map_mul, e, ← Matrix.mul_assoc, ← Matrix.map_mul, idem])

theorem rk_le (ψ : R →+* K) {δ : Type} [Fintype δ] {x : Matrix α β R} {y : Matrix γ δ R} (a : Matrix α γ R) (b : Matrix δ β R) (e : x = a * y * b) : Mx.rk (x.map ψ) ≤ Mx.rk (y.map ψ) := by
  rw [e, Matrix.map_mul, Matrix.map_mul]; exact (Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..)

theorem rk_congr {p q : Matrix α α 𝓡} (σ : Matrix β α 𝓡) (a : p * p = p) (b : q * q = q) (h : ∀ D, D ᵥ* p.map 𝓡.subtype = 0 ↔ D ᵥ* q.map 𝓡.subtype = 0) :
    Mx.rk ((σ * p).map ψ) = Mx.rk ((σ * q).map ψ) := by
  classical
  exact (rk_le ψ 1 p (by rw [Matrix.one_mul, Matrix.mul_assoc, mul_eq_of b (h · |>.2)])).antisymm (rk_le ψ 1 q (by rw [Matrix.one_mul, Matrix.mul_assoc, mul_eq_of a (h · |>.1)]))

omit [Fintype α] [Fintype γ] in
theorem blockDiagonal'_mul_rows [DecidableEq κ] (x : κ → Matrix α β R) (y : κ → Matrix β γ R) (i r c) :
    (blockDiagonal' x ⬝ of fun (u : Σ _ : κ, β) c => y u.1 u.2 c) ⟨i, r⟩ c = (x i ⬝ y i) r c :=
  (Fintype.sum_sigma _).trans ((Fintype.sum_eq_single i fun _ n => by simp [blockDiagonal'_apply_ne _ _ _ n.symm]).trans (by simp [mul_apply]))

theorem rk_corner [DecidableEq κ] (ψ : R →+* K) {e : κ → κ → R} (mul : ∀ i j k l, e i j * e k l = if j = k then e i l else 0) (sum : ∑ i, e i i = 1) {σ : Matrix β α R} {p : Matrix α α R}
    (comm : ∀ i j r c, Commute (e i j) (σ r c)) (keeps : ∀ i j, p * (e i j • p) = e i j • p) (o : κ) : Fintype.card κ * Mx.rk ((σ * (e o o • p)).map ψ) = Mx.rk ((σ * p).map ψ) := by
  classical
  have pass (i j) : σ * (e i j • p) = e i j • (σ * p) := Matrix.ext fun r c => by simp only [mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, (comm ..).left_comm]
  have key (x : R) (i j k l) : (e i j • 1 : Matrix β β R) * (x • (σ * p)) * (e k l • p) = (e i j * x * e k l) • (σ * p) := by
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, keeps, pass, smul_smul, smul_smul]
  rw [pass, show Fintype.card κ * Mx.rk ((e o o • (σ * p)).map ψ) = Mx.rk ((blockDiagonal' fun _ : κ => e o o • (σ * p)).map ψ) by
    rw [blockDiagonal'_map _ _ ψ.map_zero, rk_blocks]; simp]
  refine (rk_le ψ (of fun u r => (e o u.1 • 1 : Matrix β β R) u.2 r) (of fun r u => (e u.1 o • p) r u.2) (Matrix.ext fun ⟨i, r⟩ ⟨j, c⟩ => ?_)).antisymm
    (rk_le ψ (of fun r u => (e u.1 o • 1 : Matrix β β R) r u.2) (of fun u c => (e o u.1 • p) u.2 c) (Matrix.ext fun r c => ?_))
  · have := key 1 o i j o
    rw [one_smul] at this
    exact .trans (by by_cases h : i = j <;> simp [blockDiagonal'_apply, mul, h]) (congrFun₂ this r c).symm
  have term (i) := congrFun₂ ((Matrix.mul_assoc ..).symm.trans (key (e o o) i o o i)) r c
  have inner (i x) := blockDiagonal'_mul_rows (fun _ : κ => e o o • (σ * p)) (fun i => e o i • p) i x c
  rw [Matrix.mul_assoc, mul_apply (M := of _), Fintype.sum_sigma]
  simp only [inner, of_apply, ← mul_apply, term]; simp [mul, ← Finset.sum_mul, sum]

theorem exists_perm {U V : Set Site} (few : U.Countable) (count : V.Countable) {f : Site → Site} (inj : V.InjOn f) (off : ∀ t ∈ V, t ∉ U ∧ f t ∉ U) :
    ∃ g : 𝔖, (∀ t ∈ U, g t = t) ∧ ∀ t ∈ V, g t = f t := by
  classical
  obtain ⟨g, e⟩ := Site.exists_extend (f := fun t => if t ∈ V then f t else t) (few.union count) fun s a t b => by have := @inj s; grind
  exact ⟨g, fun t m => (e t (.inl m)).trans (by grind), fun t m => (e t (.inr m)).trans (by simp [m])⟩

end FormsAsCovers.Summit.Prime.Hulls
