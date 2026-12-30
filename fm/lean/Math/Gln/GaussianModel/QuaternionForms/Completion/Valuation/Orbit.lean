import Gln.GaussianModel.QuaternionForms.Completion.Basic
import Gln.GaussianModel.QuaternionForms.Completion.OrbitVolume.Theorems
import Gln.GaussianModel.QuaternionForms.Completion.Valuation.Proportional
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Basic.Theorems

noncomputable section
namespace QuaternionForms.Global.Orders
open GaussianFoundations.Laurent Set Function MeasureTheory Filter Topology Translations
open GaussianFoundations (Flow)
open scoped ENNReal
variable {L : Type} [CField L] {Z : Flow} {α : Translations L Z} (Γ : Ideals α) (o : α.Place) {σ τ : Z} {P Q : Profile Z} {x : Pt (Entire L)} {c : ℝ}

abbrev orb (σ : Z) : RankType (Entire L) := α.tp σ o.z.tp

theorem continuous_orb : Continuous (orb o) := continuous_type_action.comp (continuous_id.prodMk continuous_const)

theorem orb_mul (m : τ ∈ o.D) : orb o (σ * τ) = orb o σ := RankType.ext (funext fun a => by simp [mul_apply, o.mem_D.1 m])

theorem orb_eq (e : orb o σ = orb o τ) : σ⁻¹ * τ ∈ o.D := by
  have : ((σ⁻¹ * τ) • o).z = o.z := Special.ext_entire fun a m => by
    lift a to Entire L using m
    have := congr(($e).rank (α.ent σ⁻¹ a - (entire L).ofConst (o.z a)))
    simp only [orb, RankType.rank_comap, Special.tp, RankType.rank_type_hom, map_sub] at this
    simpa [mul_apply, sub_eq_zero] using this.symm
  exact fun a => (o.smul_apply a).symm.trans (by rw [this])

theorem isCompact_orbit : IsCompact o.orbit := by
  obtain ⟨K, c, h⟩ := Cocompact.exists_compact o.D
  convert c.image (continuous_orb o)
  exact subset_antisymm (range_subset_iff.2 fun σ => let ⟨_, m, k⟩ := h σ; ⟨_, k, orb_mul o m⟩) (image_subset_range ..)

theorem measurableSet_image {U : Set Z} (c : IsClosed U) : MeasurableSet (orb o '' U) := by
  obtain ⟨K, k, e⟩ := (isSigmaCompact_univ.of_isClosed_subset c (subset_univ _)).image (continuous_orb o)
  exact e ▸ .iUnion fun n => (k n).measurableSet

variable (α) in
abbrev tr (σ : Z) (x : Pt (Entire L)) : Pt (Entire L) := x.comap (α.ent σ)

theorem tr_tr : tr α σ (tr α τ x) = tr α (σ * τ) x := ext_len (by simp [-Pt.comap_comap, α.ent_mul])
theorem rank_le (x : Pt (Entire L)) (a : Entire L) : ‖x a‖ ≤ ‖(a : L)‖ := ((𝒪.incl _).comp x.hom).tp.rank_le a

theorem continuous_ent (x : Pt (Entire L)) (a) : Continuous fun σ => x (α.ent σ a) := continuous_iff_continuousAt.2 fun σ =>
  tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ => norm_nonneg _) (fun τ => by simpa using rank_le x (α.ent τ a - α.ent σ a))
    (tendsto_iff_norm_sub_tendsto_zero.1 ((α.continuous a).tendsto σ))

theorem continuous_tr (x : Pt (Entire L)) : Continuous (tr α · x) := Pt.continuous_iff.2 fun s a => by
  simpa [comp_def] using (continuous_lenTo s).comp (continuous_ent (α := α) x a)

def atPlace : Two L →ᵣ Entire L := (Var.id L).pair (o.var.map (entire L).ofConst _)

@[simp] theorem atPlace_x (a) : atPlace o (Two.x L a) = a := by simp [atPlace]
@[simp] theorem atPlace_y (a) : atPlace o (Two.y L a) = (entire L).ofConst (o.z a) := Var.pair_y ..
@[simp] theorem atPlace_base (q) : atPlace o (Two.base L q) = (entire L).ofConst q := Var.pair_base ..

attribute [irreducible] atPlace

def green (P : Profile Z) (x : Pt (Entire L)) : ℝ≥0∞ := ⨅ f ∈ Γ.I P, x.len (atPlace o f)

theorem green_mono (l : P ≤ Q) : green Γ o P x ≤ green Γ o Q x := biInf_mono fun _ m => Γ.anti l m

theorem green_scale (p : 0 < c) : green Γ o P (x.scale c) = .ofReal c * green Γ o P x := by
  simp only [green, Pt.len_scale p, ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 p).ne' ENNReal.ofReal_ne_top]

theorem green_tr : green Γ o P (tr α σ x) = green Γ o (P.sharp σ) x := by
  have (σ : Z) (P : Profile Z) (x) : green Γ o (P.sharp σ) x ≤ green Γ o P (tr α σ x) := le_iInf₂ fun f m => iInf₂_le_of_le ((α.move σ (Two.x L)).pair (Two.y L) f)
    (by rw [← Γ.of_self, Γ.of_sharp]; exact RIdeal.mem_push _ m) <| le_of_eq <| congrArg x.len <|
      DFunLike.congr_fun (Two.hom_ext (φ := (atPlace o).comp (Var.pair ..)) (ψ := (α.ent σ).comp (atPlace o)) (by simp) (by simp)) f
  exact le_antisymm (by have := this σ⁻¹ (P.sharp σ) (tr α σ x); rw [tr_tr] at this; simpa [tr]) (this ..)

theorem exists_dvd {J : RIdeal (Two L)} {f g} (m : f ∈ J) (n : g ∈ J) : ∃ d ∈ J, atPlace o d ∣ atPlace o f ∧ atPlace o d ∣ atPlace o g :=
  let ⟨u, w, p, q, e, e', _⟩ := exists_gcd (atPlace o f) (atPlace o g)
  ⟨f * Two.x L u + g * Two.x L w, add_mem (RIdeal.mul_mem m _) (RIdeal.mul_mem n _), ⟨p, by simpa⟩, q, by simpa⟩

theorem exists_seq {t} (m : t ∈ Γ.I P) : ∃ d : ℕ → Two L, d 0 = t ∧ (∀ n, d n ∈ Γ.I P) ∧ ∀ x : Pt (Entire L),
    (Antitone fun n => x.len (atPlace o (d n))) ∧ (x.len (atPlace o t) ≠ ∞ → ⨅ n, x.len (atPlace o (d n)) = green Γ o P x) := by
  obtain ⟨s, ms, gen⟩ := Γ.countable P
  choose! D mD l r using fun f g => exists_dvd o (J := Γ.I P) (f := f) (g := g)
  obtain ⟨d, rfl, succ⟩ : ∃ d : ℕ → Two L, d 0 = t ∧ ∀ n, d (n + 1) = D (d n) (s n) := ⟨Nat.rec t fun n d => D d (s n), rfl, fun _ => rfl⟩
  have md n : d n ∈ Γ.I P := by induction n <;> simp [*]
  have mono : Monotone fun n => img (atPlace o (d n)) := monotone_nat_of_le_succ fun n => by rw [img_le_img, succ]; exact l _ _ (md n) (ms n)
  refine ⟨d, rfl, md, fun x => ⟨fun _ _ h => len_le_of_dvd x (img_le_img.1 (mono h)), fun fin => ?_⟩⟩
  refine le_antisymm (le_iInf₂ fun f mf => ENNReal.le_of_forall_pos_le_add fun δ p _ => ?_) (le_iInf fun n => iInf₂_le _ (md n))
  obtain ⟨ε, q, k⟩ := exists_len_le (t := x (atPlace o (d 0))) (by simpa) (ENNReal.coe_pos.2 p)
  obtain ⟨g, mg, c, u, w, small, e⟩ := gen mf ε q
  have : (⨆ n, img (s n)) ≤ RIdeal.pull (atPlace o) (⨆ n, img (atPlace o (d n))) :=
    iSup_le fun n => img_le.2 (RIdeal.mem_pull _ |>.2 (Submodule.mem_iSup_of_mem (n + 1) (by rw [mem_img, succ]; exact r _ _ (md n) (ms n))))
  obtain ⟨n, mn⟩ := (Submodule.mem_iSup_of_directed _ mono.directed_le).1 ((RIdeal.mem_pull _).1 (this mg))
  refine iInf_le_of_le n ?_
  simp only [← Pt.len_hom]
  refine k _ (x (atPlace o g)) _ ?_ (𝒪.coe_divides.2 (map_dvd x.hom (mem_img.1 mn))) (𝒪.coe_divides.2 (map_dvd x.hom (img_le_img.1 (mono n.zero_le))))
  refine le_trans (by simp) ((rank_le x (atPlace o (f - g))).trans ?_)
  simpa [e] using (rank_mul_le_mid (atPlace o u : L) c (atPlace o w)).trans small

def massOn (P : Profile Z) : ℝ≥0∞ := .ofReal (P.comap (Cocompact.incl o.D)).mass

theorem continuous_massOn : Continuous (massOn o) := by
  have (P : Profile Z) : massOn o P = ∫⁻ σ, .ofReal (P σ) ∂(haar o.D).map (Cocompact.incl o.D) := by
    rw [lintegral_map (by fun_prop) (by fun_prop), massOn, ← Profile.lintegral_haar]; rfl
  rw [funext this]
  refine continuous_iff_continuousAt.2 fun P => Profile.continuousAt_lintegral isOpen_univ (fun K _ c => ?_) (subset_univ _)
  rw [Measure.map_apply (by fun_prop) c.measurableSet]
  exact ((Cocompact.incl o.D).isCompact_preimage c).measure_lt_top

structure IsCentre (x : Pt (Entire L)) : Prop where
  red (a : Entire L) : rks 0 (x a) = ‖o.z a‖
  unit {a : Entire L} : IsUnit (a : L) → ‖x a‖ = 1
  period {θ} : θ ∈ o.D → ∃ c > 0, tr α θ x = x.scale c

theorem rank_scale (p : 0 < c) (a) : ‖x.scale c a‖ = ‖x a‖ := by rw [Pt.scale_eq_pt p]; simp

variable {o} in
theorem IsCentre.scale (h : IsCentre o x) (p : 0 < c) : IsCentre o (x.scale c) :=
  ⟨by simpa [Pt.rks_scale p] using h.red, fun u => (rank_scale p _).trans (h.unit u), fun m => (h.period m).imp fun d k =>
    ⟨k.1, by rw [tr, Pt.comap_scale p, ← tr, k.2, Pt.scale_scale p k.1, Pt.scale_scale k.1 p, mul_comm]⟩⟩

end QuaternionForms.Global.Orders
