import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.NearlySurjectiveMap

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
open Minors.Modules (hang on_hang on_D)
seal Finset.inf Finset.sup

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P ι : Type} [MulAction G P] [Fintype ι] {ε δ η t v : ℝ} {k : SubField Ω}
  {U V : Set Site} {C C' c c' : Ω.Sub Unit} {S : Variety Ω G P} {F₀ F : S.Ground} {Y : Sheaf Ω G P ι} {M N M' : Tuple Ω G P ι} {cells : Finset (Cell G)}
  {φ p : Ω.Map Unit Unit}
set_option linter.unusedSectionVars false

theorem exists_centre {p : Cell G → Prop} (h : ∀ᶠ A in G.thin, p A) : ∃ A, p A ∧ ∃ a, (1, a) ∈ A := by
  obtain ⟨V, n, δ, pos, h⟩ := Cell.eventually_thin.1 h
  obtain ⟨W, n, div⟩ := exists_nhds_split_inv n
  obtain ⟨B, ne, supp, peak⟩ := (Cell.thin_ne_zero.and ((Cell.thin_support n).and (Cell.thin_peak_le (Width.pos_const.2 pos)))).exists
  obtain ⟨u, a, m⟩ := Cell.ne_zero.1 ne
  have one : (1, a) ∈ B.about u⁻¹ := by simpa
  exact ⟨_, h _ (Cell.ne_zero.2 ⟨_, _, one⟩) (fun g l => by rw [Cell.supp_about_eq] at l; simpa using div (g * u) (supp (by simpa using l)) _ (supp (Cell.mem_supp m)))
    fun i => by simpa using peak i, a, one⟩

def Lifts (Y : Sheaf Ω G P ι) (F : S.Ground) (M N : Tuple Ω G P ι) : Prop := ∀ χ : ι → Cell G, (∀ i, (Y.cell i).Inside (χ i)) →
  ∀ᶠ α in G.thin, ∀ η > 0, ∃ U c, U.Countable ∧ Y.LiesOn U ∧ zone F.const (U ∪ M.sites ∪ N.sites)ᶜ c ∧ 0 < rk c ∧
    Formula F.const M.sites Y.space ({ Y with cell := χ }.null M id 1) (c ⊓ N.space) (Y.space ⊓ Y.rel ⊔ hang N Y.toTuple Y.cell)
      (hang N M fun _ => α) (η * rk c)

def Spare (S : Variety Ω G P) (Y : Sheaf Ω G P ι) (M N : Tuple Ω G P ι) : Prop :=
  ∀ i a, S.bound * (Y.cell i).peak a < min ((N.frame i).width a) (min ((M.frame i).width a) ((Y.frame i).width a))

theorem Spare.le (h : Spare S Y M N) (i) : S.bound • (Y.cell i).peak ≤ (N.frame i).width ⊓ (M.frame i).width :=
  fun a => (h i a).le.trans (min_le_min_left _ (min_le_left ..))

structure Rough (Y : Sheaf Ω G P ι) (F₀ F : S.Ground) (U : Set Site) (M M' : Tuple Ω G P ι) (cells : Finset (Cell G)) (C C' : Ω.Sub Unit)
    (φ p : Ω.Map Unit Unit) (δ : ℝ) : Prop where
  coeff : zone F₀.const (U ∪ M.sites)ᶜ C ∧ zone F₀.const (U ∪ M'.sites)ᶜ C'
  mem : (zone F₀.const Uᶜ).HasMap φ ∧ F.const.HasMap p
  range : φ.range ≤ M'.space
  onto : exc (C' ⊓ M'.space) (φ.image (C ⊓ M.space)) ≤ δ
  into : exc (p.image (C ⊓ (M.space ⊓ Y.space))) (Y.null M' id 1) ≤ δ
  fixes : exc ((φ - p).image (C ⊓ Y.null M id 1)) ⊥ ≤ δ
  kernels (i x) : ∀ ψ ∈ cells, S.Fits (M.frame i) ψ → ∀ f ∈ [φ, p], exc (f.image ((M.frame i).K x ψ)) ((M'.frame i).K x ψ) ≤ δ

theorem exists_times (h : k.Rich) (v : V.Countable) (l : U ⊆ V) (z : (zone k Uᶜ).HasMap φ) (o : On V φ.graph) (m : zone k Vᶜ c) :
    ∃ g, (zone k Uᶜ).HasMap g ∧ g.range ≤ φ.range ∧ ∀ {X Y}, On V X → On V Y →
      exc (g.image X) Y ≤ exc (φ.image X) Y * rk c ∧ exc (Y ⊓ c) (g.image (X ⊓ c)) ≤ exc Y (φ.image X) * rk c := by
  obtain ⟨π, y, into, fix⟩ := (roomy_zone h (not_countable_compl v)).exists_proj m
  have oc : On _ _ := m.2
  refine ⟨φ.comp π, z.comp (y.mono (zone_mono (by simpa))), by simpa using φ.image_mono le_top, fun {X Y} a b => ?_⟩
  rw [Lin.Map.image_comp, Lin.Map.image_comp, ← excess_inf_eq_mul_rank (by sites) b oc, ← excess_inf_eq_mul_rank b (by sites) oc]
  have e := image_inf (f := φ) (A := X) (B := c) (by sites) (by sites)
  exact ⟨excess_mono₃ (e ▸ φ.image_mono (le_inf (image_le_self (On.indep_compl a y.2).symm) (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (into x)))) le_rfl,
    excess_le_of_inf le_rfl (.trans (by order) (e.ge.trans (φ.image_mono fun x l => Lin.Map.mem_image.2 ⟨x, l, fix x l.2⟩)))⟩

theorem exists_onto_null (h : Y.IsOver F) (m : ∀ i, M.frame i ∈ F.frames) (u : U.Countable) (o : Y.LiesOn U) (d : Disjoint U M.sites) (v : V.Countable)
    (off : Disjoint V (U ∪ M.sites)) : ∃ e : Ω.Map Unit Unit, (zone F.const Vᶜ).HasMap e ∧ (∀ x, e x ∈ Y.space ⊓ M.space) ∧ (∀ x ∈ Y.space ⊓ M.space, e x = x) ∧
      (∀ i x ψ, ∀ y ∈ (M.frame i).K x ψ, e y ∈ (M.frame i).K x ψ) ∧ ∀ y ∈ Y.space ⊓ Y.rel ⊔ hang M Y.toTuple Y.cell, e y ∈ Y.null M id 1 := by
  have sub := o.sites
  obtain ⟨e, z, into, fix, keep⟩ := exists_projection F.rich (Y.sum M (d.mono_left sub))
    (Sum.forall.2 ⟨fun i => F.const_space (h.mem i), fun i => F.const_space (m i)⟩) (v.union (u.union M.countable))
  have dis := (Y.sum M (d.mono_left sub)).disjoint
  simp only [Tuple.sum_space, Tuple.sum_sites] at z into fix
  refine ⟨e, z.mono (zone_mono (by sites)), into, fix, fun i x ψ => keep (On.inr (On.inr (On.mono (Frame.on_K ..) (M.subset_sites i)))) fun j =>
    (eq_or_ne j (.inr i)).imp (by rintro rfl; simp) fun n => On.compl (Frame.on_K ..) (dis n), fun y l => Lin.Map.mem_preimage.1 (mem_of l ?_)⟩
  rw [Sheaf.null_id]
  refine sup_le (fun y l => Lin.Map.mem_preimage.2 (inl ⟨into y, ?_⟩)) (Finset.sup_le fun i k y l => Lin.Map.mem_preimage.2 <| inr <|
    mem_of (A := Y.space ⊓ M.space ⊓ _) ⟨into y, keep (On.inr (on_D (le_sup_of_le_right (M.subset_sites i)) (le_sup_of_le_left (o.frame i)))) (fun j => ?_) y l⟩
      (le_sup_of_le k le_rfl))
  · exact (keep (On.inr (On.inl (Class.inf _ o.space o.rel))) (Sum.forall.2 ⟨fun i => .inl (inf_le_left.trans (Y.space_le i)),
      fun i => .inr (On.compl (Class.inf _ o.space o.rel) (d.symm.mono_left (M.subset_sites i)))⟩) y l).2
  by_cases n : j = .inr i ∨ j = .inl i
  · rcases n with rfl | rfl <;> simp
  exact .inr (On.compl (Frame.on_D ..) ((dis (not_or.1 n).1).union_right (dis (not_or.1 n).2)))

set_option maxHeartbeats 800000 in
variable (G ι) in
theorem exists_rough (t : ℝ) : ∃ ρ : ℝ, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth]
    {F₀ F : S.Ground} {U} {M N M' : Tuple Ω G P ι} {Y : Sheaf Ω G P ι}, MergedFrameTriple F₀ U M N M' t → F₀.GroundFieldLe F → Y.IsOver F → Y.LiesOn U →
      Spare S Y M N → Lifts Y F M N → ∀ cells, ∀ η > 0,
        ∃ C C' φ p, 0 < rk C' ∧ rk C * M.unit ≤ ρ * (rk C' * M'.unit) ∧ Rough Y F₀ F U M M' cells C C' φ p (η * rk C') := by
  obtain ⟨ρ, bare⟩ := exists_bare G ι t
  refine ⟨ρ, fun {Ω _ _ _ P _ S _ F₀ F U M N M' Y} h le ov lies spare lifts cells η pos => ?_⟩
  have fit := spare.le
  obtain ⟨d₁, d₂, d₃⟩ := h.apart
  have sub := lies.sites; have := M.unit_pos
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt (a := η / 3) (by positivity) (ρ * M'.unit / M.unit * Fintype.card ι)
  choose χ inside near using fun i => Minors.Modules.Tight.upper (S := S) ⟨F₀.subset (h.mem i).1, (ov.fits i).small, (fit i).trans inf_le_right⟩ (ov.fits i)
    (d₁.symm.mono (M.subset_sites i) (lies.frame i)) (fun a => (lt_min_iff.1 (spare i a)).2) ε p
  obtain ⟨α, ⟨b, c, f, zb, zc, zf, lb, pc, ratio, range, onto, ties, diag, -, ker⟩, lifts⟩ := ((bare h sub fit cells (η / 3) (by positivity)).and (lifts χ inside)).exists
  replace range := range.trans inf_le_right
  obtain ⟨R, a, cr, lr, za, pa, form⟩ := lifts (η / 3 * rk c) (by positivity)
  have ⟨R, cr, lr, inside, za⟩ : ∃ R, R.Countable ∧ Y.LiesOn R ∧ R ⊆ U ∧ zone F.const (R ∪ M.sites ∪ N.sites)ᶜ a :=
    ⟨R ∩ U, cr.mono (by simp), ⟨fun i => Set.subset_inter (lr.frame i) (lies.frame i), On.inter lr.rel lies.rel⟩, by simp, zone_mono (by gcongr; simp) za⟩
  have count := (cr.union M.countable).union N.countable
  obtain ⟨V, cv, big, ob, oc, of⟩ := Site.exists_large ((Site.eventually_subset (count.union (h.countable.union M'.countable))).and ((eventually_on b).and ((eventually_on c).and (eventually_on f.graph))))
  obtain ⟨a₀, z₀, r₀⟩ := exists_rk_zone F₀.rich (not_countable_compl cv) pa.le (rk_le_one a)
  have o₀ : On _ _ := z₀.2; have oa : On _ _ := za.2; have ob' : On _ _ := zb.2; have on := N.on_space; have om := M.on_space; have om' := M'.on_space
  have null {U} (l : Y.LiesOn U) (χ) := Sheaf.LiesOn.null (Y := { Y with cell := χ }) M id 1 ⟨l.frame, l.rel⟩
  obtain ⟨j, zj, -, ej⟩ := exists_map_onto F.rich (not_countable_compl count) za (Y := a₀) ⟨le.const z₀.1, by sites⟩ r₀.le
  have keep {X} (o : On (R ∪ M.sites ∪ N.sites) X) := (excess_eq_zero₂.2 (image_le_self (On.indep_compl o zj.2).symm)).le
  obtain ⟨q, zq, lift, kill⟩ := form.push (W' := a₀ ⊓ N.space) F.rich (cr.union M.countable) (by simp) (On.inl lr.space) (null lr χ)
    (zj.mono (zone_mono (by sites))) (Class.inf _ ⟨za.1, by sites⟩ ⟨le.const (N.const_space (h.mem · |>.2.1)), by sites⟩)
    (by rw [image_inf (On.indep_compl (On.inr on) zj.2).symm (by sites), ej, excess_self₃])
    (keep (Class.sup _ (On.inl (On.inl (Class.inf _ lr.space lr.rel))) (on_hang (by simp) (by sites [lr.sites])))) (keep (on_hang (by simp) (by sites)))
  obtain ⟨g, zg, rg, times⟩ := exists_times F₀.rich cv (by sites) zf of z₀
  obtain ⟨e, ze, -, fix, ek, en⟩ := exists_onto_null ov (fun i => le.frames (h.mem i).2.2) h.countable lies (by sites) Set.countable_empty (by simp)
  have eq : rk (c ⊓ a₀) = rk c * rk a := r₀ ▸ Indep.rk_inf (by sites)
  have key {X Y} (x : On V X) (y : On V Y) (l : exc (f.image X) Y ≤ η / 3 * rk c) :=
    nearly_image ((times x y).1.trans (mul_le_mul l r₀.le (by simp) (by positivity)))
  have third : 0 < η * rk c * rk a := by positivity
  refine ⟨b ⊓ a₀, c ⊓ a₀, g, e * g * (1 - q), eq ▸ mul_pos pc pa, by rw [eq, Indep.rk_inf (by sites), r₀]; nlinarith,
    ⟨Class.inf _ zb (zone_mono (by sites) z₀), Class.inf _ zc (zone_mono (by sites) z₀)⟩, ⟨zg, .comp (.comp ze.1 (le.const zg.1)) (.sub .one zq.1)⟩,
    rg.trans range, ?_, ?_, ?_, fun i x ψ m l => ?_⟩ <;> rw [eq]
  · grw [inf_right_comm c, inf_right_comm b, (times (by sites) (by sites)).2, onto, r₀]; exacts [by linarith, rk_nonneg _]
  · have o := Class.inf _ lies.space lies.rel
    have := key (X := Y.space ⊓ Y.rel ⊔ hang N Y.toTuple Y.cell) (Y := Y.space ⊓ Y.rel ⊔ hang M' Y.toTuple Y.cell)
      (Class.sup _ (On.mono o (by sites)) (on_hang (by sites) (by sites))) (Class.sup _ (On.mono o (by sites)) (on_hang (by sites) (by sites)))
      (by grw [f.image_sup, excess_sup_sup, excess_eq_zero₂.2 (image_le_self (On.indep_compl o zf.2).symm), diag, zero_add])
    refine (((nearly_image lift).and (this.comp (1 - q))).le (by linarith)).excess_image_le_of_nearly fun y l ⟨a, b⟩ => ?_
    exact en _ (b (a ⟨⟨l.1.2, lb l.1.1⟩, l.2.2⟩))
  · have layer : exc (Y.null M id 1 ⊓ (b ⊓ a₀)) ({ Y with cell := χ }.null M id 1) ≤ η / 3 * rk c * rk a := by
      have : exc (Y.null M id 1) ({ Y with cell := χ }.null M id 1) ≤ Fintype.card ι * ε := by
        simp only [Sheaf.null_id]
        grw [excess_sup_sup, excess_self₃, zero_add]
        simpa only [Lin.Map.image_one] using quotRank_image_sup_le (f := 1) (A := fun i => Y.space ⊓ M.space ⊓ (M.frame i).D (Y.frame i) (Y.cell i))
          (A' := fun i => Y.space ⊓ M.space ⊓ (M.frame i).D (Y.frame i) (χ i)) fun i => (nearly (near i)).excess_image_le_of_nearly fun _ h p => ⟨h.1, p h.2⟩
      have z := rk_nonneg b
      grw [excess_inf_eq_mul_rank (lies.null M id 1) (null lies χ) (by sites), Indep.rk_inf (by sites), r₀, this, (le_div_iff₀ M.unit_pos).2 ratio, ← small]
      exact le_of_eq (by ring)
    refine (((nearly layer).and ((nearly_image kill).and ((key (on_hang (by sites) (by sites)) (Class.bot _) ties).comp q))).le (by linarith)).excess_image_le_of_nearly
      fun y l ⟨a, b, c⟩ => ?_
    simp [mem_bot.1 (c (b ⟨⟨l.1.2, lb l.1.1⟩, a ⟨l.2, l.1⟩⟩)),
      fix (g y) ⟨apply_mem (On.indep_compl lies.space zg.2).symm (Y.null_le _ _ _ l.2).1, apply_mem_of_range (rg.trans range) y⟩]
  have o := On.mono ((M.frame i).on_K x ψ) (M.subset_sites i); have o' := On.mono ((M'.frame i).on_K x ψ) (M'.subset_sites i)
  have := (key (by sites) (by sites) (ker i x ψ m l)).le (δ := η * (rk c * rk a)) (by linarith)
  simp only [List.forall_mem_cons]
  exact ⟨this.excess_image_le_of_nearly fun _ a b => b a, (this.comp (1 - q)).excess_image_le_of_nearly fun _ a b => ek _ _ _ _ (b (sub_mem a (apply_mem (On.indep_compl o zq.2).symm a))), by simp⟩

variable (le : F₀.GroundFieldLe F) (u : U.Countable) (lies : Y.LiesOn U)
include le u lies

theorem Rough.rescale (h : Rough Y F₀ F U M M' cells C C' φ p δ) (z : zone F₀.const (U ∪ M.sites)ᶜ c) (z' : zone F₀.const (U ∪ M'.sites)ᶜ c') (pos : 0 < t)
    (l : t * rk C ≤ rk c) (l' : rk c' ≤ t * rk C') : ∃ φ p, φ.range ≤ c' ∧ p.range ≤ c' ∧ Rough Y F₀ F U M M' cells c c' φ p (t * δ) := by
  obtain ⟨R, r, a, b⟩ := Site.exists_large ((eventually_on φ.graph).and (eventually_on p.graph))
  obtain ⟨Φ, H⟩ := exists_rescale F₀.rich (u.union M.countable) (u.union M'.countable) r h.coeff.1 h.coeff.2 z z' pos l l'
  have mul {x} (l : x ≤ δ) := mul_le_mul_of_nonneg_left l pos.le
  have key {f : Ω.Map Unit Unit} {X Z : Ω.Sub Unit} (o : On R f.graph) (x : On (U ∪ M.sites) X) (z : On (U ∪ M'.sites) Z) := (H f).2.2.2 o x z
  have om : On (U ∪ M.sites) M.space := On.inr M.on_space; have om' : On (U ∪ M'.sites) M'.space := On.inr M'.on_space
  refine ⟨Φ φ, Φ p, (H _).2.2.1, (H _).2.2.1, ⟨z, z'⟩, ⟨(H _).1 U (by simp) h.mem.1, (H _).2.1 _ le.const h.mem.2⟩, ?_, ?_, ?_, ?_,
    fun i x ψ m k => List.forall_mem_map (f := Φ) (l := [φ, p]) |>.2 fun f n => ?_⟩
  · have := (key a (Class.top _) om').1
    rw [excess_eq_zero₂.2 ((φ.image_mono le_top).trans h.range), mul_zero] at this
    exact excess_eq_zero₂.1 (this.antisymm (exc_nonneg ..))
  · exact (key a om om').2.trans (mul h.onto)
  · refine (excess_mono₃ (Lin.Map.image_mono _ inf_le_right) le_rfl).trans ?_
    exact (key b (Class.inf _ om (On.inl lies.space)) (lies.null M' id 1)).1.trans (mul h.into)
  · refine (excess_mono₃ (Lin.Map.image_mono _ inf_le_right) le_rfl).trans ?_
    rw [← map_sub]; exact (key (f := φ - p) (Class.HasMap.sub a b) (lies.null M id 1) (Class.bot _)).1.trans (mul h.fixes)
  have o : On R f.graph := by rcases List.mem_pair.1 n with rfl | rfl; exacts [a, b]
  exact (key o (On.inr (On.mono ((M.frame i).on_K x ψ) (M.subset_sites i))) (On.inr (On.mono ((M'.frame i).on_K x ψ) (M'.subset_sites i)))).1.trans
    (mul ((excess_mono₃ (f.image_mono inf_le_right) le_rfl).trans (h.kernels i x ψ m k f n)))

theorem Rough.splitting (h : Rough Y F₀ F U M M' cells C C' φ p δ) (ov : Y.IsOver F) (a : φ.range ≤ C') (b : p.range ≤ C') (d : Disjoint U (M.sites ∪ M'.sites))
    (w : M.Within F₀ v ∧ M'.Within F₀ v) (fits : ∀ i, S.Fits (M.frame i) (Y.cell i) ∧ S.Fits (M'.frame i) (Y.cell i)) (pos : 0 < rk C')
    (hi : rk C * M.unit ≤ v * (rk C' * M'.unit)) (lo : rk C' * rk M'.space ≤ rk C * rk M.space) (e : 2 * δ ≤ ε * (rk C' * M'.unit))
    (e' : 2 * δ ≤ ε * (Y.unit * (rk C' * M'.unit)) / 2) : ∃ s : Y.Splitting F v ε cells, s.M = M ∧ s.M' = M' ∧ s.C = C ∧ s.C' = C' ∧ F₀.const s.φ.graph := by
  have om := M.on_space; have om' := M'.on_space; have oc : On _ _ := h.coeff.1.2; have oc' : On _ _ := h.coeff.2.2
  have zs : zone F₀.const Uᶜ (C ⊓ M.space) := ⟨Class.inf _ h.coeff.1.1 (M.const_space w.1.mem), by sites⟩
  have zt : zone F₀.const Uᶜ (C' ⊓ M'.space) := ⟨Class.inf _ h.coeff.2.1 (M'.const_space w.2.mem), by sites⟩
  obtain ⟨X, zx, compl⟩ := roomy_zone F₀.rich (not_countable_compl u) (h.mem.1.image zs)
  have sub := (φ.image_mono (le_top (a := C ⊓ M.space))).trans (le_inf a h.range)
  have sum : φ.image (C ⊓ M.space) ⊔ X ⊓ (C' ⊓ M'.space) = C' ⊓ M'.space := by rw [← sup_inf_assoc_of_le _ sub, compl.sup_eq_top, top_inf_eq]
  have rank := rk_sup_add_inf (φ.image (C ⊓ M.space)) (X ⊓ (C' ⊓ M'.space))
  rw [sum, ← inf_assoc, compl.inf_eq_bot, bot_inf_eq, rk_bot] at rank
  obtain ⟨f, zf, rf, ef⟩ := exists_map_onto F₀.rich (not_countable_compl u) (Class.inf _ zs (h.mem.1.preimage (Class.bot _))) (Class.inf _ zx zt) (by
    rw [← Indep.rk_inf (by sites), ← Indep.rk_inf (by sites)] at lo; linarith [φ.rk_exact (C ⊓ M.space)])
  have zero : Nearly δ (f · = 0) := (nearly_image (f := f) (X := ⊤) (Y := ⊥) (by have := h.onto; rw [excess_of_ge₂ sub] at this; rw [excess_bot₂]; linarith [rk_mono rf])).mono (by simp)
  obtain ⟨π, zπ, into, fix⟩ := (roomy_zone F.rich Set.not_countable_univ).exists_proj (X := C' ⊓ Y.null M' id 1)
    ⟨Class.inf _ (le.const h.coeff.2.1) (ov.const_null (le.frames <| w.2.mem ·) (lies.mono (by sites)) (fits · |>.2.wide) 1), on_univ _⟩
  have same : Nearly δ fun y => y ∈ C ⊓ (M.space ⊓ Y.space) → π (p y) = p y := (nearly_image h.into).mono fun y k l => fix _ ⟨apply_mem_of_range b y, k l⟩
  have nonneg := zero.nonneg
  have extra : X ⊓ (C' ⊓ M'.space) ≤ (φ + f).image (C ⊓ M.space) := ef ▸ Lin.Map.image_le_iff.2 fun y l =>
    Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨y, l.1, by simpa using l.2⟩)
  refine ⟨⟨M, M', C, C', φ + f, π * p, Uᶜ, by simpa, ⟨by sites, by sites, by sites, (h.mem.1.add zf).2⟩, ⟨w.1.mono le.frames le_rfl, w.2.mono le.frames le_rfl⟩, fits,
    ⟨le.const h.coeff.1.1, le.const h.coeff.2.1, le.const (h.mem.1.add zf).1, Class.HasMap.comp zπ.1 h.mem.2⟩, pos, hi, le_antisymm ?_ ?_,
    Lin.Map.image_le_iff.2 fun _ _ => Lin.Map.mem_preimage.2 (into _), ?_, fun i x ψ m k _ => ?_, fun i x ψ m k _ => ?_⟩, rfl, rfl, rfl, rfl, (h.mem.1.add zf).1⟩
  · exact (φ.image_add_le ..).trans (sup_le sub ((f.image_mono le_top).trans (rf.trans inf_le_right)))
  · exact sum.ge.trans (sup_le (Lin.Map.image_le_iff.2 fun y l => Lin.Map.mem_preimage.2
      (mem_of_eq (sub_mem (Lin.Map.mem_image.2 ⟨y, l, rfl⟩) (extra (apply_mem_of_range rf y))) (by simp))) extra)
  · rw [← excess_bot₂]
    exact ((zero.and (same.and (nearly_image h.fixes))).le (by linarith)).excess_image_le_of_nearly fun y l ⟨a, b, c⟩ => by
      simpa [a, b ⟨l.1, (Y.null_le _ _ _ l.2).symm⟩] using c l
  · exact ((zero.and (nearly_image (h.kernels i x ψ m k φ (by simp)))).le (by linarith)).excess_image_le_of_nearly fun y l ⟨a, b⟩ => by simpa [a] using b l.2
  · exact ((same.and (nearly_image (h.kernels i x ψ m k p (by simp)))).le (by linarith)).excess_image_le_of_nearly fun y l ⟨a, b⟩ => by
      simpa [a ⟨l.1.1.1, l.1.1.2, l.1.2⟩] using b l.2

omit le u lies in
variable (G ι) in
theorem exists_size (t : ℝ) : ∃ v, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth]
    {F₀ F : S.Ground} {U} {M N M' : Tuple Ω G P ι} {Y : Sheaf Ω G P ι}, 1 ≤ t → MergedFrameTriple F₀ U M N M' t → F₀.GroundFieldLe F → Y.IsOver F → Y.LiesOn U →
      Spare S Y M N → Lifts Y F M N → ∀ ε > 0, ∀ cells, ∃ s : Y.Splitting F v ε cells,
        s.M = M ∧ s.M' = M' ∧ min M.unit M'.unit ≤ v * (rk s.C' * M'.unit) ∧ F₀.const s.C ∧ F₀.const s.C' ∧ F₀.const s.φ.graph := by
  obtain ⟨ρ, rough⟩ := exists_rough G ι t
  obtain ⟨v, big⟩ := exists_nat_ge (max ρ (max (2 * t) (((2 * t * t) ^ (2 * G.m)) ^ Fintype.card ι)))
  simp only [max_le_iff] at big
  refine ⟨v, fun {Ω _ _ _ P _ S _ F₀ F U M N M' Y} one h le ov lies spare lifts ε pos cells => ?_⟩
  have fit := spare.le
  have pm := M.unit_pos; have pm' := M'.unit_pos; have py := Y.unit_pos; have pv : (1 : ℝ) ≤ v := by linarith
  obtain ⟨C, C', φ, p, pc, ratio, r⟩ := rough h le ov lies spare lifts cells (ε * min 1 Y.unit * M'.unit / 4) (by positivity)
  obtain ⟨c, z, e⟩ := exists_rk_zone (t := min M.unit M'.unit / M.unit) F₀.rich (not_countable_compl (h.countable.union M.countable)) (by positivity)
    ((div_le_one pm).2 (by simp))
  obtain ⟨c', z', e'⟩ := exists_rk_zone (t := min M.unit M'.unit / (v * M'.unit)) F₀.rich (not_countable_compl (h.countable.union M'.countable)) (by positivity)
    ((div_le_one (by positivity)).2 (min_le_of_right_le (by nlinarith)))
  have pc' : 0 < rk c' := by rw [e']; positivity
  have eq : rk c * M.unit = v * (rk c' * M'.unit) := by rw [e, e']; field_simp
  obtain ⟨φ, p, a, b, r⟩ := r.rescale le h.countable lies z z' (div_pos pc' pc) (le_of_mul_le_mul_right (by
    grw [mul_assoc, ratio, eq, big.1]; exact le_of_eq (by field_simp)) pm) (by field_simp; rfl)
  have wide (i) : (M.frame i).width ≤ (M'.frame i).width := by simpa [h.sum] using (N.frame i).width_pos.le
  have top (i a) : (M'.frame i).width a ≤ 2 * t := by simpa [h.sum, two_mul] using add_le_add (h.width i a).2.2 (h.width i a).1.2
  have bot (i a) : (v : ℝ)⁻¹ ≤ (M.frame i).width a := (inv_anti₀ (by positivity) (by linarith)).trans (h.width i a).1.1
  have fits (i) : S.Fits (M.frame i) (Y.cell i) := ⟨F₀.subset (h.mem i).1, (ov.fits i).small, (fit i).trans inf_le_right⟩
  have err : 2 * (rk c' / rk C' * (ε * min 1 Y.unit * M'.unit / 4 * rk C')) = ε * (min 1 Y.unit * (rk c' * M'.unit)) / 2 := by field_simp; ring
  obtain ⟨s, x, y, rfl, rfl, k⟩ := r.splitting (v := v) (ε := ε) le h.countable lies ov a b (by have ⟨a, _, b⟩ := h.apart; sites)
    ⟨⟨(h.mem · |>.1), fun i a => ⟨bot i a, by linarith [wide i a, top i a]⟩⟩, (h.mem · |>.2.2), fun i a => ⟨(bot i a).trans (wide i a), by linarith [top i a]⟩⟩
    (fun i => ⟨fits i, (fits i).of_width_le (F₀.subset (h.mem i).2.2) (wide i)⟩) pc' eq.le (by
      rw [M.rk_space, M'.rk_space, ← mul_assoc, ← mul_assoc, eq, mul_comm (v : ℝ), mul_assoc _ (v : ℝ)]
      refine mul_le_mul_of_nonneg_left (.trans ?_ (mul_le_mul_of_nonneg_right big.2.2 (prod_nonneg fun i _ => (G.vol_pos (M.frame i).width_pos).le))) (by positivity)
      rw [← card_univ, ← prod_const, ← prod_mul_distrib]
      refine prod_le_prod₀ (fun i _ => (G.vol_pos (M'.frame i).width_pos).le) fun i _ => G.vol_smul .. ▸ G.vol_mono (M'.frame i).width_pos.le fun a => ?_
      grw [Pi.smul_apply, smul_eq_mul, top, ← (h.width i a).1.1]; field_simp; rfl)
    (by grw [err, min_le_left, one_mul]; exact half_le_self (by positivity)) (by grw [err, min_le_right])
  exact ⟨s, x, y, by rw [← eq, e]; field_simp; rfl, z.1, z'.1, k⟩

end SteinbergForms.Cycle.Split
