import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.ApproximateIsomorphism

noncomputable section

namespace FormsAsCovers.Summit.Robustness

open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply lin_left lin_right unshared HasConsts moveConsts)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

variable {R Λ V Ω Ω' : Type} [Sections R] [Ring Λ] [AddCommGroup V] [Module Λ V] {k : ℕ} {G : Gauge Λ}

theorem lies_both {R : Type} [OpField R] {x y : R} {Z : Set Site} (a : Lies Z x) (b : Lies Z y) : Lies Z (x * y) :=
  (lies_prod.2 ⟨a, b⟩).of fun g e => (smul_mul' g x y).trans (congrArg (fun p : R × R => p.1 * p.2) e)

theorem gauge_corner {K : Type} [OpField K] (κ : K →+* Module.End Λ V) {A B : Submodule Λ V} (a : ∀ c, ∀ ξ ∈ A, κ c ξ ∈ A) (b : ∀ c, ∀ ξ ∈ B, κ c ξ ∈ B)
    (fin : G A B ≠ ∞) (c : K) : G (A.map (κ c)) B = .ofReal ‖c‖ * G A B := by
  let N : SubquotientModule₂ ℚ ℤ Λ := ⟨V, fun _ _ z => z, fun _ => A, fun _ => B⟩
  have o : N.Over ⟨⊤, trivial, fun _ _ => trivial⟩ :=
    ⟨⟨fun _ _ => Int.cast_add .., fun _ _ => Int.cast_mul ..⟩, fun _ _ z _ _ m => zsmul_mem (K := A) m z, fun _ _ z _ _ m => zsmul_mem (K := B) m z⟩
  have e (A) : (N.sub fun _ => A).len G 0 = G A B := by simp [N, SubquotientModule₂.len, SubquotientModule₂.part, Module.End.one_eq_id]
  rw [← e, ← e]
  exact (isRank_len 0).corner o ((e A).trans_ne fin) κ (fun c => ⟨fun _ _ z _ => Int.commute_cast _ z, fun _ ξ => ⟨a c ξ, b c ξ⟩⟩) c

variable (R) in
abbrev Rep := ℚ → ℚ → R → consts R

structure IntertwinesUpToDegree (𝓡 : Graded ℚ R) (τ : ℚ) (π π' : Rep R) (κ : ℚ → consts R) : Prop where
  off (t : ℚ) : Lies unshared (κ t).1
  comm {a b : ℚ} {s : R} : s ∈ 𝓡.sec (b - a) → b ≤ τ → κ b * π a b s = π' a b s * κ a

def Natural (φ : consts R →+* Module.End Λ V) (𝓡 : Graded ℚ R) (τ t : ℚ) (A : Rep R → Submodule Λ V) : Prop :=
  ∀ ⦃π π' κ⦄, IntertwinesUpToDegree 𝓡 τ π π' κ → ∀ ξ ∈ A π, φ (κ t) ξ ∈ A π'

theorem Natural.map {φ : consts R →+* Module.End Λ V} {𝓡 τ a b s A} (h : Natural φ 𝓡 τ a A) (m : s ∈ 𝓡.sec (b - a)) (l : b ≤ τ) :
    Natural φ 𝓡 τ b fun π => (A π).map (φ (π a b s)) := by
  rintro π π' κ t _ ⟨ξ, x, rfl⟩
  exact ⟨_, h t ξ x, by simp only [← Module.End.mul_apply, ← map_mul, t.comm m l]⟩

def common (𝓡 𝓡' : Graded ℚ R) : Graded ℚ R := ⟨𝓡.sec ⊓ 𝓡'.sec, ⟨𝓡.one_mem, 𝓡'.one_mem⟩, fun h k => ⟨𝓡.mul_mem h.1 k.1, 𝓡'.mul_mem h.2 k.2⟩⟩

def Row.In (x : Row R k Ω) (𝓡 : Graded ℚ R) : Prop := ∀ ω i, x.q ω i ∈ 𝓡.sec x.deg

def Rows (A : Set (Row R k Ω)) : Prop := A.Finite ∧ ∀ x ∈ A, 0 ≤ x.deg ∧ x.In (sections R)

@[simp] theorem rows_union {A B : Set (Row R k Ω)} : Rows (A ∪ B) ↔ Rows A ∧ Rows B := by simp only [Rows, finite_union, mem_union, or_imp, forall_and]; tauto

@[simp] theorem rows_empty : Rows (∅ : Set (Row R k Ω)) := by simp [Rows]

theorem Formal.fits_iff {P : Formal R k} {w} : P.Fits (sections R) w ↔ Rows P.gen ∧ Rows P.rel ∧ ∀ x ∈ P.gen, P.e + x.deg ∈ Icc 0 w := by
  rw [← and_assoc, ← rows_union]; exact ⟨fun h => ⟨⟨h.1, fun _ => h.2⟩, fun _ => h.3⟩, fun h => ⟨h.1.1, h.1.2 _, h.2 _⟩⟩

theorem Formal.Fits.gen {P : Formal R k} {w} (h : P.Fits (sections R) w) : Rows P.gen := (fits_iff.1 h).1

theorem Formal.Fits.rel {P : Formal R k} {w} (h : P.Fits (sections R) w) : Rows P.rel := (fits_iff.1 h).2.1

section

variable (M : Presentation R Λ k) (π : Rep R)

variable (Ω) in
def entrywise : consts R →+* Module.End Λ (Ω → M.W) :=
  .mk' ⟨⟨fun c => (M.const c).compLeft Ω, by rw [map_one]; rfl⟩, fun _ _ => by simp only [map_mul]; rfl⟩ fun _ _ => by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, map_add]; rfl

abbrev spans (A : Set (Row R k Ω)) (t : ℚ) : Submodule Λ (Ω → M.W) := ⨆ x ∈ A, x.span M π t

theorem isShut_const_elim (src : Option (Fin k)) : Layer.IsConstantStable M.const (src.elim ⊤ (coeffs M)) := fun c l => by
  obtain _ | r := src; exact fun _ _ => trivial
  exact show coeffs M r ≤ (coeffs M r).comap ((M.const c).compLeft _) from iSup₂_le fun d k => Submodule.map_le_iff_le_comap.2 fun w x =>
    Submodule.mem_iSup_of_mem (c * d) (Submodule.mem_iSup_of_mem (lies_both l k) ⟨w, x, by rw [map_mul]; rfl⟩)

variable {M π} {A B : Set (Row R k Ω)} {x : Row R k Ω} {𝓡 : Graded ℚ R} {t τ : ℚ}

theorem spans_union : spans M π (A ∪ B) t = spans M π A t ⊔ spans M π B t := iSup_union

theorem le_spans (m : x ∈ A) : x.span M π t ≤ spans M π A t := le_biSup (Row.span · M π t) m

theorem Row.In.od (h : x.In 𝓡) (full : HasConsts 𝓡) (t ω i) : od (x.q ω i) ∈ 𝓡.sec (t - (t - x.deg)) := by rw [sub_sub_cancel]; exact full.move odd (h ω i)

theorem natural_spans (full : HasConsts 𝓡) (mem : ∀ x ∈ A, x.In 𝓡) (l : t ≤ τ) : Natural (entrywise Ω M) 𝓡 τ t (spans M · A t) := fun π π' κ h =>
  show spans M π A t ≤ (spans M π' A t).comap (entrywise Ω M (κ t)) from iSup₂_le fun x m => Submodule.map_le_iff_le_comap.2 fun w i =>
    le_spans m ⟨_, isShut_const_elim M x.src (h.off (t - x.deg)) w i, funext fun ω => (lin_right ..).symm.trans <| .trans
      (by simp only [h.comm ((mem x m).od full t ω _) l]) (lin_left M.const (κ t) (fun i => π (t - x.deg) t (od (x.q ω i))) w).symm⟩

theorem spans_fixed (h : IsRep 𝓡 π) (full : HasConsts 𝓡) (mem : ∀ x ∈ A, x.In 𝓡) {ξ} (m : ξ ∈ spans M π A t) : entrywise Ω M (π t t 1) ξ = ξ :=
  (iSup₂_le fun x m => Submodule.map_le_iff_le_comap.2 fun w _ => funext fun ω => (lin_left ..).trans (by simp only [h.one_mul ((mem x m).od full t ω _)]; rfl) :
    spans M π A t ≤ LinearMap.eqLocus (entrywise Ω M (π t t 1)) .id) m

theorem Formal.part_eq {P : Formal R k} (h : IsRep 𝓡 π) (full : HasConsts 𝓡) (mem : ∀ x ∈ P.gen, x.In 𝓡) : (P.presentationModule M π).part t = spans M π P.gen (t - P.e) := by
  simp only [SubquotientModule₂.part, map_one]
  exact le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ m => (congrArg (· ∈ spans M π P.gen (t - P.e)) (spans_fixed h full mem m)).mpr m) fun _ m => ⟨_, m, spans_fixed h full mem m⟩

theorem gauge_ne_top [Fintype Ω] (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞) (A B : Submodule Λ (Ω → M.W)) : G A B ≠ ∞ :=
  ne_top_of_le_ne_top (b := G (.pi .univ fun _ : Ω => (⊤ : Submodule Λ M.W)) (.pi .univ fun _ => ⊥)) (by rw [G.pi]; exact ENNReal.sum_ne_top.2 fun _ _ => fin)
    (G.mono (by simp) (by simp))

end

variable {K : Type} [OpField K] {d : ℕ} [NeZero d] {X : Polarised K Unit d} {t τ : ℚ} {𝓡 : Graded ℚ X.Lim}

section

variable {φ : consts X.Lim →+* Module.End Λ V} {A B : Rep X.Lim → Submodule Λ V} (a : Natural φ 𝓡 τ t A) (b : Natural φ 𝓡 τ t B) (l : t ≤ τ)
  (fin : G (⊤ : Submodule Λ V) ⊥ ≠ ∞)
include a b l fin

set_option maxHeartbeats 800000

theorem Natural.corner {ν τ' π} (h : IsModel X ν τ' 𝓡 π) {x : ℝ} (i : x ∈ Ioc 0 1) :
    ∃ π', IsModel X (x * ν) τ' 𝓡 π' ∧ G ((A π').map (φ (π' t t 1))) (B π') = .ofReal x * G ((A π).map (φ (π t t 1))) (B π) := by
  obtain ⟨T, count, corner⟩ := h.corner; obtain ⟨T', count', lies⟩ := h.lies
  obtain ⟨j, off⟩ := QuaternionForms.exists_sites_embedding (count.union count')
  let J := (Function.Embedding.sectR 0 Site).trans j
  let ψ := (moveConsts J).comp (value X).symm.toRingHom
  have on (c) : Lies (T ∪ T')ᶜ (ψ c).1 := (QuaternionForms.lies_move J (Nominal.lies _)).mono (by rintro _ ⟨u, -, rfl⟩; exact off _)
  have comm (c) {a b s} (m : s ∈ 𝓡.sec (b - a)) : Commute (moveConsts odd (ψ c)) (π a b s) := Subtype.ext <| Apart.comm <|
    (QuaternionForms.lies_move odd (on c)).apart (lies m (Nominal.lies s)) <| disjoint_left.2 (by rintro _ ⟨u, n, rfl⟩; simpa using fun k => n (.inr k))
  obtain ⟨p, idem, norm⟩ := exists_idempotent (R := UltraPower K Grand.Variety.late) i.1.le i.2
  have norm' : ‖(ψ p).1‖ = x := (Diagonal.norm_ringHom ((consts X.Lim).subtype.comp ψ) p).trans norm
  have h' := (corner (ψ p) (moveConsts odd (ψ p)) (by rw [← map_mul, idem]) (fun e => by simp [e, i.1.ne] at norm') ((on p).mono (by simp)) rfl).1
  replace a := a.map (𝓡.one_mem' t) l
  have self (c) : IntertwinesUpToDegree 𝓡 τ π π fun _ => moveConsts odd (ψ c) := ⟨fun _ => Layer.lies_odd _, fun m _ => comm c m⟩
  refine ⟨_, norm' ▸ h', .trans ?_ (norm ▸ gauge_corner (φ.comp ((moveConsts odd).comp ψ)) (fun c => a (self c)) (fun c => b (self c))
    (ne_top_of_le_ne_top fin (G.mono le_top bot_le)) p)⟩
  replace idem : moveConsts odd (ψ p) * moveConsts odd (ψ p) = moveConsts odd (ψ p) := by rw [← map_mul, ← map_mul, idem]
  replace comm := @comm p
  have off : Lies unshared (moveConsts odd (ψ p)).1 := Layer.lies_odd _
  simp only [RingHom.comp_apply]; generalize moveConsts odd (ψ p) = e at idem comm off
  have one : IntertwinesUpToDegree 𝓡 τ π (fun a b s => e * π a b s) fun _ => e := ⟨fun _ => off, fun m _ => by rw [mul_assoc, ← (comm m).eq, ← mul_assoc, idem]⟩
  have two : IntertwinesUpToDegree 𝓡 τ (fun a b s => e * π a b s) π fun _ => e := ⟨fun _ => off, fun m _ => by rw [← mul_assoc, idem, (comm m).eq]⟩
  have fix (ξ) : φ e (φ e ξ) = φ e ξ := by rw [← Module.End.mul_apply, ← map_mul, idem]
  refine le_antisymm (Fixed.le_of_inf G ?_ ?_) (Fixed.le_of_inf G (Submodule.map_le_iff_le_comap.2 (a one)) ?_)
  · rintro _ ⟨ξ, x, rfl⟩; exact ⟨_, a two _ ⟨ξ, x, rfl⟩, by simp only [map_mul, Module.End.mul_apply, fix]⟩
  · rintro _ ⟨ξ, -, rfl⟩ m; simpa only [map_mul, Module.End.mul_apply, fix] using b one _ m
  · rintro _ ⟨ξ, -, rfl⟩ m; exact fix ξ ▸ b two _ m

theorem Natural.scale {μ μ' : ScaledLengthModel X} (le : 𝓡 ≤ μ.𝓡) (le' : 𝓡 ≤ μ'.𝓡) (top : τ ≤ μ.τ) (top' : τ ≤ μ'.τ) :
    (G ((A μ.π).map (φ (μ.π t t 1))) (B μ.π)).toReal / μ.ν = (G ((A μ'.π).map (φ (μ'.π t t 1))) (B μ'.π)).toReal / μ'.ν := by
  have p : 0 < μ.ν := μ.is.comes.pos; have p' : 0 < μ'.ν := μ'.is.comes.pos
  obtain ⟨α, x, ex⟩ := a.corner b l fin (μ.is.mono le) (x := μ'.ν / (μ.ν + μ'.ν)) ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  obtain ⟨β, y, ey⟩ := a.corner b l fin (μ'.is.mono le') (x := μ.ν / (μ.ν + μ'.ν)) ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  rw [div_mul_comm] at y
  obtain ⟨u, e⟩ := (x.truncate top).unique (y.truncate top')
  let κ (t) := Units.map (moveConsts odd).toMonoidHom (u t)
  have one : IntertwinesUpToDegree 𝓡 τ α β (κ · |>.1) := ⟨fun _ => Layer.lies_odd _, fun {a b s} m l => Subtype.ext (by simpa only [l, ↓reduceIte] using! e (a := a) (b := b) (s := s) m)⟩
  have two : IntertwinesUpToDegree 𝓡 τ β α fun t => (κ t)⁻¹.1 := ⟨fun _ => Layer.lies_odd _, fun m l => by
    rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, one.comm m l, Units.mul_inv_cancel_right]⟩
  replace a := a.map (𝓡.one_mem' t) l
  have key {α β κ κ'} (one : IntertwinesUpToDegree 𝓡 τ α β κ) (two : IntertwinesUpToDegree 𝓡 τ β α κ') (e : κ t * κ' t = 1) : G ((A β).map (φ (β t t 1))) (B β) ≤ G ((A α).map (φ (α t t 1))) (B α) :=
    (G.mono (X' := ((A α).map (φ (α t t 1))).map (φ (κ t))) (fun ξ m => ⟨_, a two ξ m, by rw [← Module.End.mul_apply, ← map_mul, e, map_one]; rfl⟩) (Submodule.map_le_iff_le_comap.2 (b one))).trans (G.map_le (φ (κ t)) ..)
  have := congrArg ENNReal.toReal ((key one two (κ t).mul_inv).antisymm (key two one (κ t).inv_mul))
  rw [ex, ey, ENNReal.toReal_ofReal_mul _ _ (by positivity), ENNReal.toReal_ofReal_mul _ _ (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_left_inj' (by positivity)] at this
  rw [div_eq_div_iff p.ne' p'.ne']; linarith only [this]

end

omit [NeZero d] in
theorem ScaledLengthModel.pos (μ : ScaledLengthModel X) : 0 < μ.ν := μ.is.comes.pos

omit [NeZero d] in
theorem scaledLengthModels_ring {p : _ → Prop} (h : ∀ᶠ 𝓡 in (sections X.Lim).large, p 𝓡) : ∀ᶠ μ in scaledLengthModels X, p μ.𝓡 := mem_inf_of_left (h.comap _)

omit [NeZero d] in
theorem scaledLengthModels_top (τ : ℚ) : ∀ᶠ μ in scaledLengthModels X, τ ≤ μ.τ := mem_inf_of_right ((eventually_ge_atTop τ).comap _)

instance : (scaledLengthModels X).NeBot := ((((sections X.Lim).large.basis_sets.comap _).inf (atTop_basis.comap _)).neBot_iff).2 fun {p} m => by
  obtain ⟨F, sub, count, h⟩ := Graded.eventually_large.1 m.1
  obtain ⟨ν, pos, small⟩ := exists_pos_mul_lt one_pos (((max p.2 0 : ℚ) : ℝ) ^ d)
  obtain ⟨π, is⟩ := exists_model (X := X) pos (le_max_right p.2 0) ((mul_comm ..).trans_lt small) sub count
  exact ⟨⟨is, fun _ => const_mem_generatedRing⟩, h _ subset_generatedRing, le_max_left p.2 0⟩

theorem scaledLengthModels_small {ν : ℝ} (pos : 0 < ν) : ∀ᶠ μ in scaledLengthModels X, μ.ν ≤ ν := by
  obtain ⟨τ, big, p⟩ := (((((tendsto_pow_atTop (NeZero.ne d)).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop pos).eventually_ge_atTop 1).and
    (eventually_gt_atTop 0)).exists
  refine (scaledLengthModels_top τ).mono fun μ l => le_of_mul_le_mul_right (le_trans ?_ big) (show (0 : ℝ) < τ ^ d by positivity)
  simpa using (μ.is.rank l).ge.trans (rank_le_one _)

variable {M : Presentation X.Lim Λ k} {P : Formal X.Lim k} {A B : Set (Row X.Lim k Ω)}

omit [NeZero d] in
theorem scaledLengthModels_in [Finite Ω] (count : A.Countable) (mem : ∀ x ∈ A, x.In (sections _)) : ∀ᶠ μ in scaledLengthModels X, ∀ x ∈ A, x.In μ.𝓡 :=
  scaledLengthModels_ring ((eventually_countable_ball count).2 fun x m => eventually_all.2 fun ω => eventually_all.2 fun i => Graded.eventually_mem (mem x m ω i))

omit [NeZero d] in
theorem Rows.eventually [Finite Ω] (h : Rows A) : ∀ᶠ μ in scaledLengthModels X, ∀ x ∈ A, x.In μ.𝓡 := scaledLengthModels_in h.1.countable fun x m => (h.2 x m).2

variable (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞)
include fin

theorem Formal.len_eq (count : (P.gen ∪ P.rel).Countable) (μ : ScaledLengthModel X) (mem : ∀ x ∈ P.gen ∪ P.rel, x.In μ.𝓡) (l : t - P.e ≤ μ.τ) :
    P.len M G t = ((P.presentationModule M μ.π).len G t).toReal / μ.ν := by
  refine (limsup_congr ?_).trans (limsup_const (f := scaledLengthModels X) _)
  filter_upwards [scaledLengthModels_in count fun x m ω i => μ.is.le _ (mem x m ω i), scaledLengthModels_top (t - P.e)] with μ' mem' l'
  have nat {A} (sub : A ⊆ P.gen ∪ P.rel) := natural_spans (M := M) (𝓡 := common μ'.𝓡 μ.𝓡) (fun c m => ⟨μ'.full c m, μ.full c m⟩)
    (fun x m ω i => ⟨mem' x (sub m) ω i, mem x (sub m) ω i⟩) (le_refl (t - P.e))
  simp only [SubquotientModule₂.len, SubquotientModule₂.part, map_one]
  exact (nat subset_union_left).scale (nat subset_union_right) le_rfl (gauge_ne_top fin _ _) (fun _ => inf_le_left) (fun _ => inf_le_right) l' l

theorem Formal.mdl_length_eq (count : (P.gen ∪ P.rel).Countable) (μ : ScaledLengthModel X) (mem : ∀ x ∈ P.gen ∪ P.rel, x.In μ.𝓡) (l : t - P.e ≤ μ.τ) :
    (P.presentationModule M μ.π).len G t = .ofReal (μ.ν * P.len M G t) := by
  rw [len_eq fin count μ mem l, mul_div_cancel₀ _ μ.pos.ne']; exact (ENNReal.ofReal_toReal (gauge_ne_top fin _ _)).symm

theorem Formal.gauge_eq (count : (P.gen ∪ P.rel).Countable) (μ : ScaledLengthModel X) (mem : ∀ x ∈ P.gen ∪ P.rel, x.In μ.𝓡) (l : t - P.e ≤ μ.τ) :
    G (spans M μ.π P.gen (t - P.e)) (spans M μ.π P.rel (t - P.e)) = .ofReal (μ.ν * P.len M G t) := by
  rw [← mdl_length_eq fin count μ mem l, SubquotientModule₂.len, part_eq μ.is.isRep μ.full fun x m => mem x (.inl m)]

theorem Rows.len [Fintype Ω] (a : Rows A) (b : Rows B) (e t) :
    ∀ᶠ μ in scaledLengthModels X, (Formal.mk e A B).len M G t = (G (spans M μ.π A (t - e)) (spans M μ.π B (t - e))).toReal / μ.ν := by
  have h := rows_union.2 ⟨a, b⟩
  filter_upwards [h.eventually, scaledLengthModels_top (t - e)] with μ mem l
  rw [Formal.len_eq (P := ⟨e, A, B⟩) fin h.1.countable μ mem l, SubquotientModule₂.len, Formal.part_eq (P := ⟨e, A, B⟩) μ.is.isRep μ.full fun x m => mem x (.inl m)]

end FormsAsCovers.Summit.Robustness
