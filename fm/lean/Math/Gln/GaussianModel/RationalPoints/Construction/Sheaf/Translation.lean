import Gln.GaussianModel.RationalPoints.Construction.Sheaf.Evaluation

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Rules Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] {c : Curve L Z}
  {V V' : Vars c} {F : Axis c} {x v : Axis c → Z → ℝ} {y : c.Point} {B X : L.Sub ι} {J Q : L.Sub Unit} {S : Set Site} {φ ψ : Z → ℝ} {d w η : ℝ}

namespace Vars

theorem tr_rat (h : V.Rat B) : V.tr y x B = B := subst_rat h
theorem tr_congr (h : ∀ F ∈ V.axes, x F = v F) : V.tr y x = V.tr y v := subst_congr fun F m => by rw [h F m]

section
variable {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k]

instance : (V.tr y x).KeepsScalars k := by unfold tr; infer_instance

theorem translate_scalarMap (h : V.Mov X) (f : Matrix κ ι k) : V.tr y x (X.scalarMap₂ f) = (V.tr y x X).scalarMap₂ f := (V.tr y x).map_scalarMap_of_class f h
theorem tr_kcomap (h : V.Mov X) (f : Matrix ι κ k) : V.tr y x (X.scalarComap f) = (V.tr y x X).scalarComap f := (V.tr y x).map_kcomap f h
end

def generically (P : c.Point → Class L) : Class L :=
  ⟨fun X => ∀ᶠ y in c.generic, P y X, by simp, fun h k => (h.and k).mono fun y h => (P y).inf h.1 h.2, fun h => h.mono fun y => (P y).map, fun h => h.mono fun y => (P y).comap⟩

theorem closed_generically {P : c.Point → Class L} (h : ∀ y, (P y).Closed) : (generically P).Closed := fun _ _ => IsSeqClosed.isClosed fun Y _ m t => by
  have k (n) : ∀ᶠ y in c.generic, P y (Y n) := m n
  exact (eventually_countable_forall.2 k).mono fun y k => (h y).of_tendsto t (.of_forall k)

structure Member (P : Class L) where
  ι : Type
  [finite : Finite ι]
  B : L.Sub ι
  mem : P B

attribute [instance] Member.finite

theorem sigma_Γ {ι : κ → Type} [∀ a, Finite (ι a)] (B : ∀ a, L.Sub (ι a)) : (sigma fun a => F.Γ (B a) ⊓ Q.pow (ι a)) = F.Γ (sigma B) ⊓ Q.pow _ := by
  rw [sigma_inf, Lax.map_sigma]; congr 1; ext; simp [Sigma.forall]

theorem rk_Γ_ideal (i : F.Ideal J d) (o : F.Off B) (l : w ≤ F.width) : F.width * rk (F.Γ B ⊓ (J ⊓ F.T w).pow ι) = GaussianFoundations.h0 ⊥ B (w - d) := by
  simpa using i.rk_eq o .zero l

theorem exists_translation (p l) (i : F.Ideal J d) (r : w + d ≤ F.width) : ∃ τ : PartialRankEmbedding (one F w p l).SubsheafClass L,
    (∀ {ι : Type} [Finite ι] {B : L.Sub ι}, (one F w p l).Coef B → τ B = B) ∧
      ∀ {ι : Type} [Finite ι] {B : L.Sub ι}, F.Off B → τ (F.Γ B ⊓ (F.T w).pow ι) = F.Γ B ⊓ (J ⊓ F.T (w + d)).pow ι := by
  have s : SameRanks (.id (one F w p l).Coef) (fun a : Member F.Off => F.Γ a.B ⊓ (F.T w).pow a.ι) fun a => F.Γ a.B ⊓ (J ⊓ F.T (w + d)).pow a.ι := by
    intro α _ g K k
    have o : F.Off K := off_of_rat (Finset.mem_singleton_self F) (rat_of_coef k)
    have o' := F.Off.inf (F.Off.sigma fun a => (g a).mem) o
    rw [sigma_Γ, sigma_Γ, PartialRankEmbedding.id_apply, inf_right_comm _ _ K, inf_right_comm _ _ K, ← F.Γ_const k.1 o.2, ← F.Γ_inf]
    exact mul_left_cancel₀ F.width_pos.ne' (by rw [rk_Γ_ideal i o' r, F.rk_Γ_T o' l.le, add_sub_cancel_right])
  refine ⟨s.extend.restrict (sh_le (Class.closed_span _ _) (Class.le_span _ _ ·) fun {_ ι _ B} m r => ?_), s.extend_const, fun o => s.extend_gen ⟨_, _, o⟩⟩
  rw [Finset.mem_singleton.1 m, one_w]
  exact Class.span_self _ (fun a : Member F.Off => F.Γ a.B ⊓ (F.T w).pow a.ι) ⟨ι, B, one_rat p l ▸ r⟩

theorem width_mul_corank_value (F : Axis c) (f : y.Fine) (p : Profile φ) (l : mass φ ≤ F.width) : F.width * (1 - rk (F.value y φ)) = mass φ := by
  have := rk_Γ_ideal (ι := Unit) (F.ideal_value f p) (Class.top _) le_rfl
  simp [l] at this; linarith

variable [c.Spectral] [c.spectrum.Growth]

theorem exists_near_value (g : y.General) (s : Smooth φ) (n : S.Countable) (p : 0 < η) : ∃ B Q : L.Sub Unit, c.Alg B ∧ c.C Q ∧ On Sᶜ B ∧ On Sᶜ Q ∧ Q < ⊤ ∧
    ∀ w ≤ F.width, dist (F.Γ B ⊓ F.T w ⊔ Q) (F.value y φ ⊓ F.T w ⊔ Q) < η * (1 - rk Q) := by
  obtain ⟨W, h⟩ := F.value_near g s.isOpen (F.bundle_kernel s) (half_pos p)
  obtain ⟨H, l, d⟩ := Axis.exists_wide c (n.union F.countable) W
  obtain ⟨d, d'⟩ := Set.disjoint_union_left.1 d
  obtain ⟨α, h, a, small⟩ := ((h H d' l).and <| (c.square.eventually_diagonal one_pos).and (c.square.eventually_mass_le H.width_pos)).exists
  have e := width_mul_corank_value H g.fine a.1.1.profile small
  refine ⟨H.K (Z.adj φ), H.value y α, by in_class, by in_class, by in_class, by in_class,
    Ne.lt_top fun k => a.mass_pos.ne (by simpa [k] using e), fun w l => lt_of_mul_lt_mul_left ?_ H.width_pos.le⟩
  have := h 0 .zero w l
  rw [F.K_zero, top_inf_eq, Axis.symm d' s.isOpen] at this
  nlinarith [a.mass_pos]

theorem sh_value (g : y.General) (m : F ∈ V.axes) (p : Profile φ) : V.SubsheafClass (F.value y φ ⊓ F.T (V.w F)) := by
  have k {φ} (s : Smooth φ) : V.SubsheafClass (F.value y φ ⊓ F.T (V.w F)) := V.closed_sh.of_dist fun η p => by
    obtain ⟨B, Q, b, q, o, o', l, d⟩ := exists_near_value (F := F) g s V.countable p
    have := V.sites_subset m
    simpa only [dist_comm] using exists_sh_near (A := F.value y φ ⊓ F.T (V.w F)) (η := η) ⟨q, o'⟩ (Class.top _) l (On.indep_compl (by in_class) o').symm .top_left
      (Class.sup _ (sh_Γ m ⟨b, o⟩) (sh_of_coef ⟨q, o'⟩)) (by simpa using d _ (V.lt m).le)
  obtain ⟨f, s, t⟩ := p.exists_smooth_tendsto (Zeros.Spectrum.Growth.lie c.spectrum)
  exact V.closed_sh.of_tendsto ((F.tendsto_value g.fine (fun n => (s n).profile) p t).inf_nhds tendsto_const_nhds) (.of_forall fun n => k (s n))

theorem le_value (τ : PartialRankEmbedding V.SubsheafClass L) (m : F ∈ V.axes) (g : y.General) (s : Smooth φ) (coef : ∀ Q : L.Sub Unit, V.Coef Q → τ Q = Q)
    (Γ : ∀ B : L.Sub Unit, V.Rat B → τ (F.Γ B ⊓ (F.T (V.w F)).pow Unit) = F.Γ B ⊓ J.pow Unit) : τ (F.value y φ ⊓ F.T (V.w F)) ≤ F.value y φ ⊓ J := by
  have h := sh_value g m s.profile
  simp only [pow_unit] at Γ
  refine le_inf (excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' (le_of_forall_pos_le_add fun η p => ?_)))
    ((τ.mono h (sh_T m) inf_le_right).trans_eq (by simpa using Γ ⊤ (Class.top _)))
  obtain ⟨S, n, o⟩ := exists_on (τ (F.value y φ ⊓ F.T (V.w F)))
  obtain ⟨B, Q, b, q, ob, oq, l, d⟩ := exists_near_value (F := F) g s (n.union V.countable) (half_pos p)
  replace b : V.Rat B := ⟨b, On.mono ob (by simp)⟩
  replace q : V.Coef Q := ⟨q, On.mono oq (by simp)⟩
  have k := sh_Γ m b; have d₁ := d _ (V.lt m).le; have d₂ := d _ le_rfl; have q' := sh_of_coef q
  rw [pow_unit] at k
  rw [← τ.dist_eq (V.SubsheafClass.sup k q') (V.SubsheafClass.sup h q'), τ.map_sup k q', τ.map_sup h q', Γ B b, coef Q q, dist_comm] at d₁
  rw [F.T_width, inf_top_eq, inf_top_eq] at d₂
  refine le_of_mul_le_mul_right ?_ (show 0 < 1 - rk Q by simpa using rk_strictMono l)
  rw [← excess_sup_pow₂ (On.indep_compl (On.inl o) oq) (On.indep_compl (On.inr (F.on_value (V.sites_subset m))) oq), pow_unit]
  grw [excess_triangle₄ _ (F.Γ B ⊔ Q), excess_mono₃ le_rfl (show F.Γ B ⊓ J ⊔ Q ≤ F.Γ B ⊔ Q by order), excess_le_dist₂, excess_le_dist₂]
  linarith

theorem eq_value (τ : PartialRankEmbedding V.SubsheafClass L) (m : F ∈ V.axes) (g : y.General) (s : Smooth φ) (coef : ∀ Q : L.Sub Unit, V.Coef Q → τ Q = Q)
    (Γ : ∀ B : L.Sub Unit, V.Rat B → τ (F.Γ B ⊓ (F.T (V.w F)).pow Unit) = F.Γ B ⊓ J.pow Unit)
    (r : F.width * rk (F.value y φ ⊓ J) = max (V.w F - mass φ) 0) : τ (F.value y φ ⊓ F.T (V.w F)) = F.value y φ ⊓ J := by
  refine F.eq_of_le (le_value τ m g s coef Γ) ?_
  rw [τ.rk_eq (sh_value g m s.profile), r]
  simpa using (rk_Γ_ideal (ι := Unit) (F.ideal_value g.fine s.profile) (Class.top _) (V.lt m).le).ge

theorem rk_value_ideal (i : F.Ideal (J ⊓ Q) (d + η)) (l : w + d ≤ F.width) : F.width * rk (Q ⊓ (J ⊓ F.T (w + d))) = max (w - η) 0 := by
  simpa [inf_assoc, inf_left_comm, ← sub_sub] using rk_Γ_ideal (ι := Unit) i (Class.top _) l

theorem val_const (h : c.C X) : ∀ᶠ y in c.generic, y.Dom X ∧ y X = X := (c.eventually_dom (c.alg_of_const h)).mono fun y d => ⟨d, y.map_const h⟩

theorem val_K (F : Axis c) (h : c.C Q) : ∀ᶠ y in c.generic, ∀ ψ, Profile ψ → y.Dom (F.K ψ ⊓ Q) ∧ y (F.K ψ ⊓ Q) = F.value y ψ ⊓ Q := by
  filter_upwards [val_const h, F.eventually_value] with y q k ψ p
  exact ⟨y.Dom.inf (k ψ p).1 q.1, by rw [y.emb.map_inf (k ψ p).1 q.1, (k ψ p).2, q.2]⟩

theorem sh_val (h : V.Mov X) : ∀ᶠ y in c.generic, y.Dom X ∧ ∀ z, V.SubsheafClass (y (c.tr z X)) := by
  have : ∀ᶠ y in c.generic, y.Dom X ∧ V.SubsheafClass (y X) := by
    refine moving_le_of_generators (closed_generically fun y => y.emb.closed_preimage y.closed V.closed_sh) (fun r => ?_) (fun m r => ?_) (fun {F ψ} m p => ?_) h
    · exact (c.eventually_dom r.1).mono fun y d => ⟨d, sh_of_coef ⟨y.const _, y.on r.2⟩⟩
    · exact (val_const (const_of_sh (sh_Γ m r))).mono fun y d => ⟨d.1, by simpa only [d.2] using sh_Γ m r⟩
    · exact ((val_K F (F.const_T (V.w F))).and Curve.general).mono fun y ⟨k, g⟩ => ⟨(k ψ p).1, by simpa only [(k ψ p).2] using sh_value g m p⟩
  exact (this.and (c.eventually_smul this)).mono fun y h => ⟨h.1.1, fun z => (h.2 z).2⟩

theorem exists_substitutes (p l) (i : F.Ideal J d) (r : w + d ≤ F.width) : ∃ φ, (one F w p l).Substitutes (fun _ ψ => F.K ψ ⊓ (J ⊓ F.T (w + d))) φ := by
  obtain ⟨τ, coef, Γ⟩ := exists_translation p l i r
  have m : F ∈ (one F w p l).axes := by simp
  have j := c.C.inf i.const (F.const_T (w + d))
  let R : Matching L L :=
    { Rel X Y := ∀ᶠ y in c.generic, y.Dom X ∧ y.Dom Y ∧ (one F w p l).SubsheafClass (y X) ∧ τ (y X) = y Y
      top := by simp
      inf h k := (h.and k).mono fun y ⟨⟨a, b, s, e⟩, a', b', s', e'⟩ => by
        rw [y.emb.map_inf a a', y.emb.map_inf b b', τ.map_inf s s', e, e']; exact ⟨Class.inf _ a a', Class.inf _ b b', Class.inf _ s s', rfl⟩
      map f _ _ h := h.mono fun y ⟨a, b, s, e⟩ => by
        rw [y.emb.map_map f a, y.emb.map_map f b, τ.map_map f s, e]; exact ⟨Class.map _ a, Class.map _ b, Class.map _ s, rfl⟩
      comap f _ _ h := h.mono fun y ⟨a, b, s, e⟩ => by
        rw [y.emb.map_comap f a, y.emb.map_comap f b, τ.map_comap f s, e]; exact ⟨Class.comap _ a, Class.comap _ b, Class.comap _ s, rfl⟩
      rk_eq h := h.exists.elim fun y ⟨a, b, s, e⟩ => by rw [← y.emb.rk_eq b, ← e, τ.rk_eq s, y.emb.rk_eq a] }
  refine (substitutes_of_matching (V := one F w p l) R (fun r => ?_) (fun {G ι _ B} n r => ?_) fun {G ψ} n q => ?_).imp fun φ h => h.1
  · exact (c.eventually_dom r.1).mono fun y d => ⟨d, d, sh_of_coef ⟨y.const _, y.on r.2⟩, coef ⟨y.const _, y.on r.2⟩⟩
  · rw [Finset.mem_singleton.1 n]
    refine ((val_const (const_of_sh (sh_Γ m r))).and (val_const (c.C.inf (F.const_Γ B) (c.C.pow j)))).mono fun y ⟨a, b⟩ => ?_
    rw [F.K_zero, top_inf_eq, a.2, b.2]
    exact ⟨a.1, b.1, sh_Γ m r, by rw [one_w, Γ (off_of_rat m r)]⟩
  · rw [Finset.mem_singleton.1 n]
    refine ((val_K F (F.const_T ((one F w p l).w F))).and <| (val_K F j).and <| i.inf_value.and Curve.general).mono fun y ⟨a, b, i, g⟩ => ?_
    rw [(a ψ q).2, (b ψ q).2]
    refine ⟨(a ψ q).1, (b ψ q).1, sh_value g m q, ?_⟩
    obtain ⟨f, s, t⟩ := q.exists_smooth_tendsto (Zeros.Spectrum.Growth.lie c.spectrum)
    replace t := F.tendsto_value g.fine (fun n => (s n).profile) q t
    refine tendsto_nhds_unique (((τ.tendsto_iff (.of_forall fun n => sh_value g m (s n).profile) (sh_value g m q)).2
      (t.inf_nhds tendsto_const_nhds)).congr fun n => ?_) (t.inf_nhds tendsto_const_nhds)
    exact eq_value τ m g (s n) (fun _ => coef) (fun _ r => by rw [one_w, Γ (off_of_rat m r)]) (by rw [one_w, rk_value_ideal (i _ (s n).profile) r])

namespace Fits
variable (f : V.Fits x) (g : y.General)
include f g

theorem tr : V.Substitutes (fun F ψ => F.value y (x F) ⊓ F.K ψ ⊓ F.T (V.w F + mass (x F))) (V.tr y x) :=
  substitutes_of_only (fun _ _ => ⟨by in_class, by in_class⟩) fun F m =>
    (exists_substitutes (V.pos m) (V.lt m) (F.ideal_value g.fine (f.profile m)) (f.lt m).le).imp fun _ h => h.congr (by simp [inf_assoc, inf_left_comm])

theorem tr_Γ (m : F ∈ V.axes) (h : V.Rat B) :
    V.tr y x (F.Γ B ⊓ (F.T (V.w F)).pow ι) = F.Γ B ⊓ (F.value y (x F) ⊓ F.T (V.w F + mass (x F))).pow ι := by
  simpa only [F.K_zero, inf_top_eq] using (f.tr g).Γ m h

theorem tr_K (m : F ∈ V.axes) (p : Profile ψ) : V.tr y x (F.K ψ ⊓ F.T (V.w F)) = F.value y (x F) ⊓ F.K ψ ⊓ F.T (V.w F + mass (x F)) := (f.tr g).K m p
theorem tr_T (m : F ∈ V.axes) : V.tr y x (F.T (V.w F)) = F.value y (x F) ⊓ F.T (V.w F + mass (x F)) := by simpa using (f.tr g).T m
theorem translate_ambient : V.tr y x V.amb = V.axes.inf fun F => F.value y (x F) ⊓ F.T (V.w F + mass (x F)) := by simpa using (f.tr g).amb
theorem translate_ambient_le_wide : V.tr y x V.amb ≤ f.wide.amb := (f.translate_ambient g).trans_le (Finset.inf_mono_fun fun _ m => f.wide_w m ▸ inf_le_right)

theorem sh_value (m : F ∈ V.axes) : f.wide.SubsheafClass (F.value y (x F) ⊓ F.T (V.w F + mass (x F))) := f.wide_w m ▸ Vars.sh_value (V := f.wide) g m (f.profile m)

theorem moving_value_inf (F) (m : F ∈ V.axes) (ψ) (p : Profile ψ) : f.wide.Mov (F.value y (x F) ⊓ F.K ψ ⊓ F.T (V.w F + mass (x F))) := by
  rw [inf_inf_distrib_right]
  exact Class.inf _ (moving_of_subsheaf (f.sh_value g m)) (f.wide_w m ▸ moving_K_inf_T (V := f.wide) m p)

theorem sh_tr (h : V.SubsheafClass X) : f.wide.SubsheafClass (V.tr y x X) := by
  refine (sh_le ((V.tr y x).closed_preimage V.closed_moving f.wide.closed_sh) (fun b => ⟨moving_of_subsheaf (sh_of_coef b), ?_⟩) (fun m r => ⟨moving_of_subsheaf (sh_Γ m r), ?_⟩) h).2
  · simpa only [tr_rat (rat_of_coef b)] using sh_of_coef (V := f.wide) b
  · have := Class.inf _ (sh_Γ (V := f.wide) m r) (Class.pow _ (f.sh_value g m))
    rwa [inf_assoc, ← pow_inf, f.wide_w m, inf_eq_right.2 inf_le_right, ← f.tr_Γ g m r] at this

theorem moving_translate (h : V.Mov X) : f.wide.Mov (V.tr y x X) := (f.tr g).moving_wide_subst f (f.moving_value_inf g) (fun _ => inf_le_right) h
theorem on_tr (h : V.Mov X) (l : V.sites ⊆ S) (o : On S X) : On S (V.tr y x X) := (f.tr g).on (fun _ _ => by in_class) h l o

theorem tr_le (h : V.Mov X) (l : X ≤ V.amb.pow ι) : V.tr y x X ≤ f.wide.amb.pow ι := by
  grw [(V.tr y x).mono h (Class.pow _ V.moving_ambient) l, (V.tr y x).map_pow V.moving_ambient, f.translate_ambient_le_wide g]

theorem shift_tr (h : V.Mov X) (z : Z) : c.tr z (V.tr y x X) = V.tr y x (c.tr z X) := by
  refine ext_of_moving ((c.tr z).comp (V.tr y x) fun _ _ _ h => alg_of_moving (f.moving_translate g h))
    ((V.tr y x).comp ((c.tr z).restrict fun _ _ _ => alg_of_moving) fun _ _ _ h => moving_shift h z) h (fun r => ?_) (fun m r => ?_) fun {F _} m p => ?_
  all_goals change c.tr z (V.tr y x _) = V.tr y x (c.tr z _)
  · rw [tr_rat r, tr_rat (rat_shift r z)]
  · rw [c.tr_const (const_of_sh (sh_Γ m r)), c.tr_const (const_of_sh (f.sh_tr g (sh_Γ m r)))]
  · rw [shift_K_T _ p, f.tr_K g m p, f.tr_K g m (p.shift z), inf_assoc, inf_assoc, (c.tr z).map_inf (by in_class) (by in_class),
      shift_K_T _ p, c.tr_const (F.const_value ..)]

theorem tr_freeze (l : V' ≤ V) (z : ∀ F ∈ V.axes, F ∉ V'.axes → x F = 0) (h : V.Mov X) : V.tr y x X = V'.tr y x X :=
  (f.tr g).freeze l (((f.mono l).tr g).congr fun _ m _ _ => by rw [(l m).2]) (by simp +contextual [z, Axis.value_zero _ g.fine]) h

theorem tr_extend (l : V' ≤ V) (h : V'.Mov X) (o : On (V.sites \ V'.sites)ᶜ X) : V.tr y x X = V'.tr y x X :=
  (f.tr g).extend l (((f.mono l).tr g).congr fun _ m _ _ => by rw [(l m).2]) h o

theorem ev_value (m : F ∈ V.axes) (s : Smooth φ) : V.ev x (F.value y φ ⊓ F.T (V.w F)) = F.value y φ ⊓ (F.K (x F) ⊓ F.T (V.w F + mass (x F))) :=
  eq_value ((V.ev x).restrict fun _ _ _ => moving_of_subsheaf) m g s (fun _ b => ev_rat (rat_of_coef b)) (fun _ => f.ev_Γ m) (by
    simpa [inf_assoc, sub_right_comm _ (mass φ)] using (F.ideal_value g.fine s.profile).rk_eq (ι := Unit) (Class.top _) (f.profile m) (f.lt m).le)

theorem tr_value {y' : c.Point} (g' : y'.General) (m : F ∈ V.axes) (s : Smooth φ) (i : F.Ideal (F.value y (x F) ⊓ F.value y' φ) (mass (x F) + mass φ)) :
    V.tr y x (F.value y' φ ⊓ F.T (V.w F)) = F.value y (x F) ⊓ F.value y' φ ⊓ F.T (V.w F + mass (x F)) :=
  (eq_value ((V.tr y x).restrict fun _ _ _ => moving_of_subsheaf) m g' s (fun _ b => tr_rat (rat_of_coef b)) (fun _ => f.tr_Γ g m)
    (rk_value_ideal i (f.lt m).le)).trans (by ac_rfl)

theorem ev_tr (k : V.Fits v) (s : V.Fits (x + v)) (h : V.Mov X) : f.wide.ev v (V.tr y x X) = k.wide.tr y x (V.ev v X) := by
  have a := f.of_add (fun _ => k.smooth) s
  have b := k.of_add (fun _ => f.smooth) (add_comm x v ▸ s)
  refine (((f.tr g).comp f (f.moving_value_inf g) (fun _ => inf_le_right) a.ev).congr fun F m ψ p => ?_).unique
    (k.ev.comp k k.moving_kernel_add_inf (fun _ => inf_le_right) (b.tr g)) h
  rw [← k.wide_w m, ← f.wide_w m, b.tr_K g m ((k.profile m).add p), inf_inf_distrib_right,
    PHom.map_inf _ (moving_of_subsheaf (Vars.sh_value (V := f.wide) g m (f.profile m))) (moving_K_inf_T m p), a.ev_K m p, a.ev_value g m (f.smooth m), k.wide_w m, f.wide_w m, add_right_comm]
  have := F.K_anti (k.profile m) ((k.profile m).add p) (le_add_of_nonneg_right p.1)
  order

omit g in
theorem val_ev (h : V.SubsheafClass X) : ∀ᶠ y in c.generic, y.Dom (V.ev x X) ∧ ∀ z, y (c.tr z (V.ev x X)) = V.tr y (fun F => Z.shift z (x F)) X := by
  let E (z : Z) := V.ev fun F => Z.shift z (x F)
  let P (y : c.Point) (z : Z) := (y.emb.comp ((E z).restrict (Q := (E z).preimage y.Dom) fun _ _ _ => And.left) fun _ _ _ => And.right).equalizer
    (V.tr y fun F => Z.shift z (x F)).toPHom
  have mem {ι : Type} [Finite ι] {X : L.Sub ι} (h : V.SubsheafClass X) (y) : (⨅ z, P y z) X ↔ ∀ z, y.Dom (E z X) ∧ y (E z X) = V.tr y (fun F => Z.shift z (x F)) X :=
    Class.iInf_apply.trans (forall_congr' fun _ => ⟨fun p => ⟨p.1.1.2, p.2⟩, fun p => ⟨⟨⟨moving_of_subsheaf h, p.1⟩, moving_of_subsheaf h⟩, p.2⟩⟩)
  have : ∀ᶠ y in c.generic, (⨅ z, P y z) X := by
    refine sh_le (closed_generically fun y => Class.closed_iInf fun z => closed_equalizer _ _ ((E z).closed_preimage V.closed_moving y.closed) V.closed_moving)
      (fun b => (val_const b.1).mono fun y e => (mem (sh_of_coef b) y).2 fun z => by rwa [ev_rat (rat_of_coef b), tr_rat (rat_of_coef b)]) (fun {F ι _ B} m r => ?_) h
    refine ((val_const (F.const_Γ B)).and <| (val_K F (F.const_T (V.w F + mass (x F)))).and Curve.general).mono fun y ⟨a, k, g⟩ => (mem (sh_Γ m r) y).2 fun z => ?_
    obtain ⟨d, e⟩ := k _ ((f.profile m).shift z)
    rw [(f.shift z).ev_Γ m r, (f.shift z).tr_Γ g m r, mass_shift, y.emb.map_inf a.1 (y.Dom.pow d), y.emb.map_pow d, e, a.2]
    exact ⟨y.Dom.inf a.1 (y.Dom.pow d), rfl⟩
  refine this.mono fun y p => ?_
  rw [mem h] at p
  exact ⟨by simpa [E] using (p 1).1, fun z => by rw [f.shift_ev (moving_of_subsheaf h), c.tr_const (const_of_sh h)]; exact (p z).2⟩

end Fits
end Vars
end GaussianFoundations.Points.Construction
