import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.ThickModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Graded.Defs

noncomputable section

namespace FormsAsCovers.Summit.Robustness

open GaussianFoundations GaussianFoundations.Laurent Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply lin_left lin_right unshared HasConsts moveConsts)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal
open FormsAsCovers.Blur.ModuleRanks.Layer (berth relationSites)

variable {R R₂ Λ ι : Type} [Sections R] [OpField R₂] [Ring Λ] [Fintype ι] [DecidableEq ι] {k : ℕ} {G : Gauge Λ} {t : ℚ}

section

variable (x : R → R₂) (Φ : ℚ × ℚ → ℚ × ℚ → R₂ → R) (M : Presentation R Λ k) (a : ℚ) (θ : R) (T : ℚ)

variable (k) in
abbrev seed : Row R k Unit := .direct Φ (T + a) none (0, a) fun _ => x θ

abbrev blurRows (E : Set ((ℚ × ℚ) × R₂)) : Set (Row R k Unit) := (range fun r => .direct Φ (T + a) (some r) (0, M.deg r) fun i => moveHom relationSites (x (M.q r i))) ∪
  (fun p => .direct Φ (T + a) none ((0, a) + p.1) fun _ => x θ * p.2) '' E

abbrev Formal.inner (E : ι → Set ((ℚ × ℚ) × R₂)) : Formal R k := .diag (seed k x Φ a θ T) fun i => blurRows x Φ M a θ T (E i)

end

theorem mem_cut_iff {𝓢 : Graded (ℚ × ℚ) R₂} {N : SubquotientModule₂ (ℚ × ℚ) R₂ Λ} (o : N.Over 𝓢) {E D ξ} (sub : E ⊆ 𝓢.all) (m : ξ ∈ N.part D) :
    ξ ∈ (N.bot D).map (N.act D D 1) ⊔ N.ideal E N.top D ↔ ξ ∈ (N.cut E).bot D := by
  refine ⟨fun i => mem_sup_of_le i (Submodule.map_le_iff_le_comap.2 (o.bot (𝓢.one_mem' D))) le_rfl, fun i => ?_⟩
  obtain ⟨u, i₀, v, j, rfl⟩ := Submodule.mem_sup.1 i
  exact Submodule.add_mem_sup ⟨u, i₀, o.eq_of_part ((Submodule.add_mem_iff_left _ (o.ideal_le sub j)).1 m)⟩ j

variable {K : Type} [OpField K] {d : ℕ} {X : Polarised K Unit d}

structure Sees (x : X.Lim → R₂) (𝓢 : Graded (ℚ × ℚ) R₂) (Φ Φ' : ℚ × ℚ → ℚ × ℚ → R₂ → X.Lim) (M : Presentation X.Lim Λ k) (a : ℚ) (θ : X.Lim) (T τ : ℚ) (B : ℝ) (μ : ScaledLengthModel X)
    (κ : ℚ → (consts X.Lim)ˣ) : Prop where
  maps : 𝓢.Maps μ.𝓡 Prod.snd Φ
  mem : θ ∈ μ.𝓡.sec a
  rows : ∀ x ∈ givenRows M, x.In μ.𝓡
  const : ∀ r ∈ insert (seed k x Φ' a θ T) (blurRows x Φ' M a θ T ∅), ∀ i, r.q () i ∈ consts X.Lim
  one {t : ℚ} : t ≤ τ → Φ (t, T) (t, T) 1 ∈ consts X.Lim ∧ ‖Φ (t, T) (t, T) 1‖ ≤ B
  eqn {t p} : t ≤ τ → p ∈ 𝓢.all → Lies (range Layer.spare)ᶜ p.2 → ∃ u : (consts X.Lim)ˣ,
    κ t * (μ.π (T - p.1.2 + a) (T + a) (ev (Φ ((t, T) - p.1) (t, T) p.2)) * μ.π (T - p.1.2) (T - p.1.2 + a) (od θ)) =
      μ.π (t - p.1.1) t (od (moveHom paritySiteEmbedding (moveHom berth (Φ' ((0, T + a) - ((0, a) + p.1)) (0, T + a) (x θ * p.2))))) * u
  rel {t : ℚ} : t ≤ τ → ∀ r, ∃ u : (consts X.Lim)ˣ, Lies unshared u.1.1 ∧ ∀ i,
    κ t * (μ.π (T + a) (T + a) (ev (Φ (t, T) (t, T) 1)) * μ.π (T + a - M.deg r) (T + a) (od (M.q r i))) =
      μ.π t t (od (moveHom paritySiteEmbedding (moveHom berth (Φ' ((0, T + a) - (0, M.deg r)) (0, T + a) (moveHom relationSites (x (M.q r i))))))) * u
  off (t : ℚ) : Lies unshared (κ t).1.1
  unit : ∃ e : consts X.Lim, ∀ t ≤ τ, κ t * μ.π (T + a) (T + a) (ev (Φ (t, T) (t, T) 1)) = μ.π t t (od e.1) * κ t

namespace Sees

set_option maxHeartbeats 800000

variable [NeZero d] [NeZero k] {x : X.Lim → R₂} {𝓢 : Graded (ℚ × ℚ) R₂} {Φ Φ' : ℚ × ℚ → ℚ × ℚ → R₂ → X.Lim} {M : Presentation X.Lim Λ k} {a T τ : ℚ} {θ : X.Lim} {B : ℝ}
  {μ : ScaledLengthModel X} {κ : ℚ → (consts X.Lim)ˣ} (h : Sees x 𝓢 Φ Φ' M a θ T τ B μ κ)
include h

local notation "ℳ" => inside M a θ μ.π

omit [NeZero d] [NeZero k] in
theorem restrict {𝓢₀ : Graded (ℚ × ℚ) R₂} {Ψ} (maps : 𝓢₀.Maps μ.𝓡 Prod.snd Ψ) (le : 𝓢₀.all ⊆ 𝓢.all) (same : ∀ a b, ∀ f ∈ 𝓢₀.sec (b - a), Φ a b f = Ψ a b f) :
    Sees x 𝓢₀ Ψ Φ' M a θ T τ B μ κ :=
  have one (t : ℚ) := same _ _ _ (𝓢₀.one_mem' (t, T))
  ⟨maps, h.mem, h.rows, h.const, fun l => one _ ▸ h.one l, fun {t _} l m => same _ _ _ (Graded.mem_sub m (t, T)) ▸ h.eqn l (le m), fun {t} l => one t ▸ h.rel l, h.off,
    h.unit.imp fun _ h t l => one t ▸ h t l⟩

theorem laws : (ℳ).Over μ.𝓡 := image_mdl_eq_inside M a θ μ.π ▸ Formal.over μ fun x m => m.elim (fun e => e ▸ fun _ _ => h.mem) (h.rows x)

omit [NeZero d] in
theorem span_eqn {p} (l : t ≤ τ) (m : p ∈ 𝓢.all) (off : Lies (range Layer.spare)ᶜ p.2) {A : Submodule Λ M.W} (stable : ∀ c, ∀ ξ ∈ A, M.const c ξ ∈ A) :
    (Submodule.pi univ fun _ => A).map (entrywise Unit M (μ.π (t - p.1.1) t (od (moveHom paritySiteEmbedding (moveHom berth (Φ' ((0, T + a) - ((0, a) + p.1)) (0, T + a) (x θ * p.2))))))) =
      (((Submodule.pi univ fun _ => A).map (entrywise Unit M (μ.π (T - p.1.2) (T - p.1.2 + a) (od θ)))).map (((ℳ).box Φ).act ((t, T) - p.1) (t, T) p.2)).map
        (entrywise Unit M (κ t)) := by
  obtain ⟨u, e⟩ := h.eqn l m off
  dsimp only [Prod.snd_sub]; rw [map_entrywise, map_entrywise, mul_assoc, e, ← map_entrywise]
  refine congrArg _ (le_antisymm (fun ξ m => ⟨entrywise Unit M u⁻¹.1 ξ, fun i o => stable _ _ (m i o), by simp [entrywise_mul]⟩) ?_)
  rintro _ ⟨ξ, m, rfl⟩ i o; exact stable _ _ (m i o)

omit [NeZero d] in
theorem span_seed (l : t ≤ τ) : (seed k x Φ' a θ T).span M μ.π t = (((ℳ).box Φ).part (t, T)).map (entrywise Unit M (κ t)) := (span_scalar ..).trans <| by
  simpa only [Submodule.pi_top, Prod.fst_zero, Prod.snd_zero, sub_zero, add_zero, mul_one] using!
    h.span_eqn (p := (0, 1)) l 𝓢.one_mem (.of_fixed smul_one) (A := ⊤) fun _ _ => id

variable {E : Set ((ℚ × ℚ) × R₂)}

omit [NeZero d] in
theorem spans_rows (l : t ≤ τ) (sub : ∀ p ∈ E, p ∈ 𝓢.all ∧ Lies (range Layer.spare)ᶜ p.2) : spans M μ.π (blurRows x Φ' M a θ T E) t =
    (((ℳ).bot T).map (((ℳ).box Φ).act (t, T) (t, T) 1) ⊔ ((ℳ).box Φ).ideal E ((ℳ).box Φ).top (t, T)).map (entrywise Unit M (κ t)) := by
  rw [spans_union, Submodule.map_sup]; simp only [spans, iSup_range, iSup_image, SubquotientModule₂.ideal, Submodule.map_iSup]
  refine congrArg₂ _ (iSup_congr fun r => ?_) (biSup_congr fun p m => (span_scalar ..).trans ?_)
  · obtain ⟨u, off, e⟩ := h.rel l r
    simp only [Row.span, map_lin, e, sub_zero]; exact (lin_unit M (isShut_const_elim M _) _ off).symm
  simpa only [Submodule.pi_top, Prod.fst_add, zero_add] using! h.span_eqn l (sub p m).1 (sub p m).2 (A := ⊤) fun _ _ => id

theorem mem_rows (l : t ≤ τ) (sub : ∀ p ∈ E, p ∈ 𝓢.all ∧ Lies (range Layer.spare)ᶜ p.2) {ξ} (m : ξ ∈ ((ℳ).box Φ).part (t, T)) :
    entrywise Unit M (κ t) ξ ∈ spans M μ.π (blurRows x Φ' M a θ T E) t ↔ ξ ∈ (((ℳ).box Φ).cut E).bot (t, T) := by
  have o : ((ℳ).box Φ).Over 𝓢 := h.laws.pull h.maps
  rw [h.spans_rows l sub]
  have inj := ((Module.End.isUnit_iff _).1 ((κ t).isUnit.map (entrywise Unit M))).1
  rw [← Submodule.mem_comap, Submodule.comap_map_eq_of_injective inj]
  exact (mem_cut_iff o (fun p m => (sub p m).1) m :)

theorem len (l : t ≤ τ) (sub : ∀ p ∈ E, p ∈ 𝓢.all ∧ Lies (range Layer.spare)ᶜ p.2) :
    (((ℳ).box Φ).cut E).len G (t, T) ≤ G (spans M μ.π {seed k x Φ' a θ T} t) (spans M μ.π (blurRows x Φ' M a θ T E) t) := by
  rw [spans, iSup_singleton, h.span_seed l, G.map_left]; exact Fixed.le_of_inf G le_rfl fun _ m => (h.mem_rows l sub m).1

variable {E : ι → Set ((ℚ × ℚ) × R₂)} (sub : ∀ i, ∀ p ∈ E i, p ∈ 𝓢.all ∧ Lies (range Layer.spare)ᶜ p.2) (fin : G (⊤ : Submodule Λ M.W) ⊥ ≠ ∞)

include sub fin in
theorem rest_le (l : t ≤ τ) {A : Submodule Λ M.W} (stable : ∀ c, ∀ ξ ∈ A, M.const c ξ ∈ A) :
    (Formal.inner x Φ' M a θ T E).rest M G A μ.π t ≤ .ofReal B * (Formal.image M a θ).rest M G A μ.π T := by
  have o : ((ℳ).box Φ).Over 𝓢 := h.laws.pull h.maps
  have m : θ ∈ μ.𝓡.sec (T + a - T) := by simpa using h.mem
  let φ := (entrywise Unit M).comp ((moveConsts even).comp (moveConsts even))
  let S (A : Submodule Λ M.W) := (Submodule.pi univ fun _ => A).map (entrywise Unit M (μ.π T (T + a) (od θ)))
  have keeps {A : Submodule Λ M.W} (stable : ∀ c, ∀ ξ ∈ A, M.const c ξ ∈ A) (c) : S A ≤ (S A).comap (φ c) := by
    rintro _ ⟨ξ, i, rfl⟩; exact ⟨φ c ξ, fun j o => stable _ _ (i j o), LinearMap.congr_fun ((μ.commute m c).map (entrywise Unit M)).eq.symm ξ⟩
  have bot (c) : (ℳ).bot T ≤ ((ℳ).bot T).comap (φ c) := fun ξ i => by
    have := h.laws.bot (sub_self T ▸ μ.full _ c.2) ξ i
    dsimp only at this
    rwa [show μ.π (T + a) (T + a) (ev c.1) = moveConsts even (moveConsts even c) * μ.π (T + a) (T + a) 1 from Subtype.ext (μ.is.const (moveConsts even c).2 (μ.full _ (moveConsts even c).2) _),
      ← entrywise_mul, spans_fixed μ.is.isRep μ.full h.rows i] at this
  obtain ⟨const, small⟩ := h.one l
  have key := gauge_consts (G := G) φ (B := (ℳ).bot T ⊔ S A) (keeps (A := ⊤) fun _ _ => id)
    (fun c => (sup_le ((bot c).trans (Submodule.comap_mono le_sup_left)) ((keeps stable c).trans (Submodule.comap_mono le_sup_right)) :)) (gauge_ne_top fin _ _) ⟨_, const⟩
  have part : (S ⊤).map (φ ⟨_, const⟩) = ((ℳ).box Φ).part (t, T) := by
    simp only [S, φ, SubquotientModule₂.part, Submodule.pi_top, RingHom.comp_apply, map_entrywise]; congr 2
    have c := (moveConsts even ⟨_, const⟩).2
    nth_rw 1 [← μ.is.isRep.one_mul (s := od θ) (μ.full.move odd m), ← mul_assoc]; exact congrArg (· * _) (Subtype.ext (μ.is.const c (μ.full _ c) _).symm)
  rw [part] at key; simp only [S, Submodule.pi_top] at key
  grw [rest_image, ← small, ← key]
  change G (spans M μ.π {Row.diag ι _} (t - 0)) (spans M μ.π (⋃ i, Row.single i '' blurRows x Φ' M a θ T (E i)) (t - 0) ⊔ _) ≤ _
  rw [iSup_singleton, spans_diag, sub_zero, h.span_seed l, G.map_left, G.map_left]
  refine Fixed.le_of_inf G le_rfl fun ξ i j => ?_
  obtain ⟨u, j₀, v, j', rfl⟩ := Submodule.mem_sup.1 j
  rw [← o.eq_of_part i, map_add]
  refine add_mem (Submodule.mem_sup_left ((mem_spans_pi μ.is.isRep).2 fun i => (h.spans_rows l (sub i)).ge ⟨_, Submodule.mem_sup_left ⟨u, j₀, rfl⟩, rfl⟩)) (Submodule.mem_sup_right ?_)
  have := (lin_scalar M A _).trans (h.span_eqn (p := (0, 1)) l 𝓢.one_mem (.of_fixed smul_one) stable)
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, add_zero, mul_one] at this ⊢
  obtain ⟨w, i, e⟩ := this.ge ⟨_, ⟨v, j', rfl⟩, rfl⟩
  exact ⟨w, i, funext fun _ => congrFun e ()⟩

include fin in
theorem core : (Formal.inner x Φ' M a θ T E).HasCore M G μ.π τ fun A => .ofReal B * (Formal.image M a θ).rest M G A μ.π T := by
  refine ⟨(Formal.inner x Φ' M a θ T fun _ : ι => ∅).rel, ⟨rfl, by rintro _ rfl; rfl, iUnion_mono fun _ => image_mono (union_subset_union_right _ (image_mono (empty_subset _))), ?_⟩,
    fun _ stable t l => h.rest_le (E := fun _ : ι => ∅) (by simp) fin l stable⟩
  rintro _ (rfl | j); exact ⟨rfl, fun _ => h.const _ (.inl rfl)⟩
  obtain ⟨i, r, m, rfl⟩ := mem_iUnion.1 j
  refine ⟨by obtain ⟨r, rfl⟩ | ⟨_, ⟨⟩, _⟩ := m; rfl, fun (j : ι) l => ?_⟩
  dsimp only; rw [Pi.single_apply]; split_ifs; exacts [h.const r (.inr m) l, zero_mem _]

variable (mem : ∀ r ∈ (Formal.inner x Φ' M a θ T E).gen ∪ (Formal.inner x Φ' M a θ T E).rel, r.In μ.𝓡)
include mem

include fin in
theorem thick {m : ℝ≥0} (pos : 0 < τ) (top : τ ≤ μ.τ) (l : .ofReal B * (ℳ).len G T ≤ .ofReal (X.tower.v * τ ^ d) * m) :
    ((Formal.inner x Φ' M a θ T E).presentationModule M μ.π).Thick μ.𝓡 G X.geometry.toSpace {0} m := by
  refine thick_of_const μ (C₀ := ⋃ i : ι, Row.single i '' blurRows x Φ' M a θ T ∅) fin ?_ (by gcongr; exact union_subset_union_right _ (image_mono (empty_subset _))) mem pos top
    (le_trans ?_ l)
  · rintro _ (rfl | j); exact ⟨rfl, fun _ => h.const _ (.inl rfl)⟩
    obtain ⟨i, r, m, rfl⟩ := mem_iUnion.1 j
    refine ⟨by obtain ⟨r, rfl⟩ | ⟨_, ⟨⟩, _⟩ := m; rfl, fun j l => ?_⟩
    dsimp only; rw [Pi.single_apply]; split_ifs; exacts [h.const r (.inr m) l, zero_mem _]
  have key := h.rest_le (E := fun _ : ι => ∅) (by simp) fin le_rfl (A := ⊥) (by simp)
  rw [rest_image] at key
  simp only [Formal.rest, Submodule.pi_univ_bot, Submodule.map_bot, iSup_bot, sup_bot_eq, sub_zero] at key
  simpa only [SubquotientModule₂.len, SubquotientModule₂.part, map_one, map_entrywise, μ.is.isRep.one_mul (a := T) (b := T + a) (s := od θ) (μ.full.move odd (by simpa using h.mem))] using key

end Sees

end FormsAsCovers.Summit.Robustness
