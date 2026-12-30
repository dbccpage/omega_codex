import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.ExactSubsheaves
import Gln.GaussianModel.RationalPoints.Construction.Configurations.Main

noncomputable section
namespace GaussianFoundations.Points.Construction.Vars
open Finset Lin.Sub Filter Topology Function Regular
open Rules (mass comass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {ι I : Type} [Finite ι]
  {V : Vars c} {G N : L.Sub Unit} {D : Axis c → Z → ℝ}

def alone {F} (m : F ∈ V.axes) : Vars c :=
  ⟨{F}, Pi.single F (V.w F), by simp +contextual, by simpa using V.pos m, by simpa using V.lt m, by simp +contextual⟩

theorem alone_le {F} (m : F ∈ V.axes) : alone m ≤ V := fun _ => by simp +contextual [alone, m]

structure AllWidths (A : Finset (Axis c)) (N : L.Sub Unit) : Prop where
  sh {V : Vars c} : V.axes = A → V.SubsheafClass (N ⊓ V.amb)
  sections : ∀ F ∈ A, ∃ B, F.Off B ∧ F.Γ B = N

namespace AllWidths

theorem finsetInf {A : Finset (Axis c)} {s : Finset I} {N : I → L.Sub Unit} (h : ∀ i ∈ s, AllWidths A (N i)) : AllWidths A (s.inf N) := by
  refine inf_induction (p := AllWidths A) ⟨fun _ => Class.inf _ (Class.top _) (subsheaf_ambient _), fun _ _ => ⟨⊤, Class.top _, by simp⟩⟩
    (fun _ a _ b => ⟨fun e => ?_, fun F m => ?_⟩) h
  · rw [inf_inf_distrib_right]; exact Class.inf _ (a.sh e) (b.sh e)
  · obtain ⟨X, x, rfl⟩ := a.sections F m
    obtain ⟨Y, y, rfl⟩ := b.sections F m
    exact ⟨_, Class.inf _ x y, F.Γ_inf ..⟩

theorem link {F H : Axis c} {ψ} (f : F ∈ V.axes) (h : H ∈ V.axes) (ne : F ≠ H) (s : Smooth ψ) : AllWidths V.axes (H.Γ (F.K ψ)) := by
  have d := V.disjoint f h ne
  refine ⟨fun {W} e => ?_, fun G m => ?_⟩
  · rw [← e] at f h
    have a : (alone f).sites = F.sites := by simp [Vars.sites, alone]
    have n : (alone f).New H (W.w H) := ⟨a ▸ d, by simpa [alone] using ne.symm, W.pos h, W.lt h⟩
    have k := n.sh_sections (moving_K_inf_T (F := F) (by simp [alone]) s.profile) (by in_class) (F.bundle_kernel_inf_truncation s _)
    have l : n.vars ≤ W := fun G m => by
      obtain rfl | rfl : G = H ∨ G = F := by simpa [alone] using m
      all_goals simp [alone, f, h, ne]
    replace k := sh_extend l k (On.mono (S := n.vars.sites) (by
      rw [n.vars_sites, a]
      exact Class.inf _ (H.on_Γ Set.subset_union_left (On.inr (by in_class))) (On.inl (by in_class))) Set.disjoint_sdiff_right.subset_compl_right)
    rw [Axis.Γ_inf, H.Γ_const (F.const_T _) (by in_class), pow_unit, show (alone f).w F = W.w F by simp [alone]] at k
    simpa only [inf_assoc, inf_eq_right.2 (ambient_le h), inf_eq_right.2 (ambient_le f)] using Class.inf _ k W.subsheaf_ambient
  by_cases a : G = H
  · exact ⟨F.K ψ, by subst a; in_class, by rw [a]⟩
  by_cases b : G = F
  · exact ⟨H.K (Z.adj ψ), by subst b; in_class, b ▸ (Axis.symm d (s.profile.isOpen s.test.continuous)).symm⟩
  have := V.disjoint m h a
  have := V.disjoint m f b
  exact ⟨_, by in_class, G.Γ_const (H.const_Γ _) (by in_class)⟩

theorem ev (h : AllWidths V.axes N) (f : V.Fits D) : V.ev D (N ⊓ V.amb) = N ⊓ V.ev D V.amb := by
  have one {W : Vars c} {F φ} (h : AllWidths W.axes N) (m : F ∈ W.axes) (f : W.Fits (Pi.single F φ)) :
      W.ev (Pi.single F φ) (N ⊓ W.amb) = N ⊓ W.ev (Pi.single F φ) W.amb := by
    obtain ⟨B, b, e⟩ := h.sections F m
    have z : ∀ G ∈ W.axes, G ∉ (alone m).axes → (Pi.single F φ : Axis c → Z → ℝ) G = 0 := by simp +contextual [alone]
    have k : (alone m).Fits (Pi.single F φ) := ⟨fun a => f.1 (alone_le m a).1, fun a => (alone_le m a).2 ▸ f.2 (alone_le m a).1⟩
    have a : F ∈ (alone m).axes := by simp [alone]
    have r : (alone m).Rat B := ⟨b.1, by simpa [Vars.sites, alone] using b.2⟩
    have u := moving_of_le_vars (alone_le m) (moving_of_subsheaf W.subsheaf_ambient)
    have l : W.amb ≤ F.T ((alone m).w F) := by simpa [alone] using ambient_le m
    rw [f.ev_freeze (alone_le m) z (moving_of_subsheaf (h.sh rfl)), f.ev_freeze (alone_le m) z (moving_of_subsheaf W.subsheaf_ambient), ← e]
    nth_rw 1 [← inf_eq_right.2 l, ← inf_assoc, ← pow_unit (Q := F.T _)]
    rw [PHom.map_inf _ (moving_of_subsheaf (sh_Γ a r)) u, k.ev_Γ a r, pow_unit, ← k.ev_T a, inf_assoc, inf_eq_right.2 (PHom.mono _ u (moving_of_subsheaf (sh_T a)) l)]
  suffices ∀ t ⊆ V.axes, ∀ D, V.Fits D → (∀ F ∈ V.axes, F ∉ t → D F = 0) → V.ev D (N ⊓ V.amb) = N ⊓ V.ev D V.amb from this _ le_rfl D f (by tauto)
  have u := moving_of_subsheaf V.subsheaf_ambient
  have u' := moving_of_subsheaf (h.sh rfl)
  intro t
  induction t using Finset.induction with
  | empty => intro _ D _ z; rw [ev_congr (v := 0) (by simpa using z), ev_zero u, ev_zero u']
  | insert F t _ ih =>
    intro l D f z
    obtain ⟨m, l⟩ := insert_subset_iff.1 l
    have k : V.Fits (update D F 0) := by
      constructor <;> intro G a <;> by_cases e : G = F
      exacts [by simpa [e] using V.fits_zero.1 a, by simpa [e] using f.1 a, by simpa [e] using V.fits_zero.2 a, by simpa [e] using f.2 a]
    have k' : k.wide.Fits (Pi.single F (D F)) := by
      constructor <;> intro G a <;> (try rw [k.wide_w a]) <;> by_cases e : G = F
      exacts [by simpa [e] using f.1 a, by simpa [e] using V.fits_zero.1 a, by simpa [e] using f.2 a, by simpa [e] using f.2 a]
    rw [show D = update D F 0 + Pi.single F (D F) from funext fun G => by by_cases e : G = F <;> simp [e], ← k.ev_ev k' u, ← k.ev_ev k' u',
      ih l _ k fun G a b => by by_cases e : G = F <;> simp [e, z G a, b]]
    nth_rw 1 [← inf_eq_right.2 k.eval_ambient_le_wide, ← inf_assoc]
    rw [PHom.map_inf _ (moving_of_subsheaf (h.sh (V := k.wide) rfl)) (k.moving_eval u), one (W := k.wide) h m k', inf_assoc,
      inf_eq_right.2 (PHom.mono _ (k.moving_eval u) (moving_of_subsheaf (subsheaf_ambient _)) k.eval_ambient_le_wide)]

end AllWidths

variable {s : Finset I} {F : I → Axis c} {g : WeightedConfiguration c.spectrum I}

theorem Fits.ambient_eq (f : V.Fits D) {w : I → ℝ} (a : V.axes = s.image F) (e : ∀ i ∈ s, V.w (F i) = w i) : V.ev D V.amb = WeightedConfiguration.ambient F s w (D ∘ F) := by
  rw [f.eval_ambient, a, inf_image]; exact inf_congr rfl fun i m => by simp [e i m]

namespace Presents
section
variable (p : V.Presents s F g G) {x : Axis c → c.spectrum.N}
include p

theorem mem {i} (m : i ∈ s) : F i ∈ V.axes := p.axes ▸ mem_image_of_mem F m
theorem ν_eq (D) : V.ν D = ∑ i ∈ s, comass ((D ∘ F) i) := by rw [ν, p.axes, sum_image p.inj]; rfl

theorem allWidths : AllWidths V.axes (WeightedConfiguration.states F s g.ψ) := .finsetInf fun j b => .finsetInf fun i a => by
  by_cases e : i = j
  · simpa [e, g.self] using AllWidths.finsetInf (A := V.axes) (s := (∅ : Finset I)) (N := ⊥) (by simp)
  · exact .link (p.mem a) (p.mem b) (mt (p.inj a b) e) (p.room.divisor i a j b).smooth

theorem sh : V.SubsheafClass G := p.eq ▸ p.allWidths.sh rfl

theorem on_sites : On V.sites G := p.eq ▸ Class.inf _ (Class.finsetInf _ fun _ b => Class.finsetInf _ fun _ a =>
  Axis.on_Γ _ (V.sites_subset (p.mem b)) (Axis.on_K _ (V.sites_subset (p.mem a)))) V.on_ambient

theorem ev (f : V.Fits D) : V.ev D G = g.along F s (D ∘ F) := by rw [p.eq, p.allWidths.ev f, f.ambient_eq p.axes p.w, WeightedConfiguration.along]

theorem fits (d : V.Lifts x D) : WeightedConfiguration.Fits F s g.w (D ∘ F) :=
  ⟨fun _ a _ b e => V.disjoint (p.mem a) (p.mem b) (mt (p.inj a b) e), fun _ m => d.divisor (p.mem m), fun i m => p.w i m ▸ (d.lt (p.mem m)).le⟩

omit p in
theorem _root_.GaussianFoundations.Points.Construction.Vars.exists_lifts_all (V : Vars c) (x) : ∃ D, V.Lifts x D ∧ c.spectrum.classOf ∘ D = x := by
  obtain ⟨η, pos, r⟩ := V.exists_room
  obtain ⟨D, h⟩ := exists_lifts x pos
  exact ⟨D, ⟨fun _ => (h _).1, fun _ => (h _).2.1, fun {F} m => by linarith [r F m, (h F).2.2.1]⟩, funext fun _ => (h _).2.1⟩

theorem tame (x) : Tame (V.ev (V.lift x) V.amb) (V.ev (V.lift x) G) := by
  classical
  have d := V.lifts x
  have f := p.fits d
  rw [p.ev d.fits, d.fits.ambient_eq p.axes p.w]
  obtain ⟨C, -, h⟩ := WeightedConfiguration.exists_slopesGe (c := c) p.room (.span ℝ (s.image fun i => c.spectrum.classOf (V.lift x (F i)) : Finset _))
  exact ⟨(WeightedConfiguration.subquotient_along_ambient f).1, ⟨_, (h _ _ f fun i m => Submodule.subset_span (mem_image_of_mem _ m)).1⟩, _, by rw [pow_unit]; exact WeightedConfiguration.slopesLe_quot p.room f⟩

theorem fin (x) : V.Fin x G := ⟨p.sh, moving_of_subsheaf p.sh, (p.tame x).bdl⟩

variable [DecidableEq I]

theorem rk_eq : rk G = g.rank s / ∏ i ∈ s, (F i).width := by
  have d := V.lifts 0
  rw [← WeightedConfiguration.rk_along p.room (p.fits d), ← p.ev d.fits, PartialRankEmbedding.rk_eq _ (moving_of_subsheaf p.sh), mul_div_cancel_left₀ _ (prod_pos fun i _ => (F i).width_pos).ne']

theorem deg_eq (x) : V.deg x G = g.degree s (x ∘ F) / ∏ i ∈ s, (F i).width := by
  obtain ⟨D, d, e⟩ := V.exists_lifts_all x
  have h := WeightedConfiguration.ht_along p.room (p.fits d)
  have := prod_pos (s := s) fun i _ => (F i).width_pos
  rw [← comp_assoc, e] at h
  rw [d.deg_eq (p.fin x) (by simp [p.eq]), p.ev d.fits, p.rk_eq, p.ν_eq]
  field_simp; linarith

theorem extend (d : V.Lifts x D) {H w} (n : d.fits.wide.New H w) (r : (g.extend s (D ∘ F) (w - V.ν D)).Room s.insertNone) :
    n.vars.Presents s.insertNone (Option.elim' H F) (g.extend s (D ∘ F) (w - V.ν D)) (H.Γ (V.ev D G) ⊓ (H.T w).pow Unit) := by
  have ne i (m : i ∈ s) : F i ≠ H := fun e => n.notMem (e ▸ p.mem m)
  have a : n.vars.axes = s.insertNone.image (Option.elim' H F) := by ext; simp [p.axes, Option.exists, eq_comm]
  have e : ∀ i ∈ s.insertNone, n.vars.w (Option.elim' H F i) = (g.extend s (D ∘ F) (w - V.ν D)).w i := by
    rintro (_ | i) m
    · simp [WeightedConfiguration.extend, p.ν_eq]
    · simp at m; simp [WeightedConfiguration.extend, ne i m, d.fits.wide_w (p.mem m), p.w i m]
  refine ⟨a, ?_, e, r, ?_⟩
  · rintro (_ | i) m (_ | j) m' k <;> simp at m m' k ⊢
    exacts [ne j m' k.symm, ne i m k, p.inj m m' k]
  have k := n.vars.fits_zero.ambient_eq a e
  rw [ev_zero (moving_of_subsheaf (subsheaf_ambient _))] at k
  rw [k, p.ev d.fits, pow_unit]
  refine ((WeightedConfiguration.along_extend (fun i m => n.disjoint.mono_left (V.sites_subset (p.mem m))) (p.fits d).divisor _).trans ?_).symm
  rw [← p.ν_eq, sub_add_cancel]

theorem exact : V.Exact G fun x v => g.chi s (x ∘ F) (v ∘ F) / ∏ i ∈ s, (F i).width := by
  refine ⟨p.sh, by simp [p.eq], p.tame, fun {x D} d => ?_⟩
  filter_upwards [(tendsto_atTop_add_const_right _ (-V.ν D) tendsto_id).eventually (WeightedConfiguration.eventually_room p.room (p.fits d).divisor)] with w r
  filter_upwards with H n v
  have q := p.extend d n r
  refine ⟨q.fin _, ?_⟩
  have a (g : WeightedConfiguration c.spectrum (Option I)) : g.degree s.insertNone (update v H 0 ∘ Option.elim' H F) = g.degree s.insertNone (Option.elim' 0 (v ∘ F)) := by
    have e : ∀ i ∈ s.insertNone, (update v H 0 ∘ Option.elim' H F) i = Option.elim' 0 (v ∘ F) i := by
      rintro (_ | i) m
      exacts [by simp, update_of_ne (fun e => n.notMem (by rw [← e]; exact p.mem (by simpa using m))) ..]
    exact congrArg Neg.neg (WeightedConfiguration.DeterminantCycleExpansion.der_congr _ (fun _ _ _ _ => rfl) fun i a j b => by simp only [WeightedConfiguration.outer, e i a, e j b])
  have b : g.chi s (c.spectrum.classOf ∘ D ∘ F) (v ∘ F) = g.chi s (x ∘ F) (v ∘ F) :=
    sum_congr rfl fun i a => sum_congr rfl fun j _ => WeightedConfiguration.DeterminantCycleExpansion.det_congr _ fun k _ l b => by
      simp only [update_apply]; split_ifs <;> simp [WeightedConfiguration.outer, d.classOf (p.mem a), d.classOf (p.mem b)]
  have := H.width_pos
  rw [New.q, q.deg_eq, a, WeightedConfiguration.degree_extend, b, p.deg_eq, prod_insertNone]
  simp; field_simp

theorem euler_eq (x v) : V.euler G x v = g.chi s (x ∘ F) (v ∘ F) / ∏ i ∈ s, (F i).width := by rw [p.exact.euler_eq]

end

theorem variance_le [DecidableEq I] {b : WeightedConfiguration.Bond c.spectrum} {m : WeightedConfiguration.Matching I} (p : V.Presents s F (b.gas m) G) (k : m.Closed s)
    {U : Submodule ℝ c.spectrum.N} [FiniteDimensional ℝ U] {x : Axis c → c.spectrum.N} (u : ∀ i ∈ s, x (F i) ∈ U) :
    ∫ t, (t - (b.gas m).chern s (x ∘ F)) ^ 2 ∂V.slopes x ⊥ G ≤ rk G * (2 * WeightedConfiguration.spread U ^ 2 * ∑ i ∈ s, m.size (x ∘ F) i ^ 2) := by
  have d := V.lifts x
  have e i (a : i ∈ s) : (c.spectrum.classOf ∘ V.lift x ∘ F) i = (x ∘ F) i := d.classOf (p.mem a)
  rw [Vars.slopes, MeasureTheory.integral_map (by fun_prop) (by fun_prop), ← (V.ev (V.lift x)).rk_eq (moving_of_subsheaf p.sh), p.ev d.fits, PHom.map_bot, p.ν_eq]
  convert b.variance_le (V := U) k (p.fits d) fun i a => (congrArg (· ∈ U) (e i a)).mpr (u i a) using 4 with t i a
  · simp only [b.chern_bondConfiguration k, sub_right_inj]; exact sum_congr rfl fun i a => by rw [e i a, e _ (k i a)]
  · simp only [WeightedConfiguration.Matching.size, e i a, e _ (k i a)]

end Presents

theorem IsGas.exact (h : V.IsGas G) : V.Exact G (V.euler G) := by classical exact let ⟨_, _, _, _, p⟩ := h; p.exact.self
theorem IsGas.on (h : V.IsGas G) : On V.sites G := let ⟨_, _, _, _, p⟩ := h; p.on_sites

abbrev _root_.GaussianFoundations.Points.Construction.Regular.free (S : Zeros.Spectrum Z) (w : I → ℝ) : WeightedConfiguration S I :=
  ⟨w, fun _ _ => 0, fun _ _ => by ext; simp [Flow.adj], fun _ => rfl⟩

theorem _root_.GaussianFoundations.Points.Construction.Regular.margin_zero (S : Zeros.Spectrum Z) : S.Margin 0 0 0 := Zeros.Spectrum.Principal.zero.margin

theorem presents_ambient (V : Vars c) : V.Presents V.axes id (free _ V.w) V.amb :=
  ⟨by simp, Set.injOn_id _, by simp, ⟨by simp, 0, by simp [margin_zero], by simpa using fun _ => V.pos⟩, by simp [WeightedConfiguration.states]⟩

theorem isRegularSubobject_ambient (V : Vars c) : V.IsGas V.amb := ⟨_, _, _, _, V.presents_ambient⟩

end GaussianFoundations.Points.Construction.Vars
