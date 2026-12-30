import Gln.GaussianModel.RankTwo.Arithmetic.Defs
import Gln.GaussianModel.MaassForms.Automorphic.GaloisExtension.GaloisClosure
import Gln.GaussianModel.MaassForms.RichFields.Subfield

noncomputable section

namespace RankTwoForms.Arithmetic.Closure
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Lin.Sub Filter Topology
open GaussianFoundations.Flow (line)

variable {L : Lin} [World L] {Θ : Integers.Theta L} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α]

variable (C : Closure Θ) {F : SubField L} {A B X : L.Sub ι}

class Has (F : SubField L) : Prop where
  le : F ≤ C.field

instance : C.Has C.field := ⟨le_rfl⟩
instance : C.Has Θ.field := ⟨C.le⟩

instance : C.Has C.old.field := ⟨C.auxiliary_comparison.trans C.le⟩

theorem constants_le : constants L ≤ C.field := Θ.constants_le.trans C.le
theorem act_const (t) (h : Neutral X) : C.act t X = X := (C.act_base t (Θ.constants_le h)).trans (Θ.cover.act.const _ h)

def move (t : LogLeg) (g : C.G) : PartialFieldEmb C.field L := (C.act t).comp (C.gal g) fun _ _ _ => C.gal.mem g

theorem move_apply (t g) : C.move t g X = C.act t (C.gal g X) := rfl
theorem move_mem (t g) (h : C.field X) : C.field (C.move t g X) := C.act_mem _ (C.gal.mem g h)
theorem move_one (t) (h : C.field X) : C.move t 1 X = C.act t X := by rw [move_apply, C.gal.one_apply h]
theorem move_zero (g) (h : C.field X) : C.move 0 g X = C.gal g X := C.act_zero (C.gal.mem g h)
theorem move_base (t g) (h : Θ.field X) : C.move t g X = C.act t X := by rw [move_apply, C.gal.fixes g h]
theorem move_const (t g) (h : Neutral X) : C.move t g X = X := (C.move_base t g (Θ.constants_le h)).trans (C.act_const _ h)

theorem move_move (s t : LogLeg) (g g') (h : C.field X) (z : s.2.2 = 0 := by first | assumption | rfl) :
    C.move t g' (C.move s g X) = C.move (s + t) (g * g') X := by
  simp only [move_apply]
  rw [← C.act_gal _ _ (C.gal.mem g h) z, ← C.gal.mul_apply _ _ h, C.act_act _ _ (C.gal.mem _ h) (.inl z)]

def flow : Acts line C.field :=
  ⟨fun u => C.act (line.pos u, 0), C.constants_le, fun _ _ => C.act_mem _, C.act_zero, fun _ _ _ m => by simp [C.act_act _ _ m],
    fun m => (C.continuous_act m).comp (line.continuous_pos.prodMk continuous_const), fun _ _ => C.act_const _⟩

theorem flow_apply (u) : C.flow u X = C.act (line.pos u, 0) X := rfl

section
variable [Large L]

theorem cover_le {Z} (N : GaussianFoundations.Integers.Cover C.old Z) : N.field ≤ C.field := C.isClosure_base.le N.galExt.isGaloisExt

theorem exists_restriction {Z} (N : GaussianFoundations.Integers.Cover C.old Z) (t g) :
    ∃ u, Z.pos u = t.1 ∧ ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N.field X → N.act u X = C.move t g X :=
  have ⟨_, _, _, _, _, _, ⟨E⟩⟩ := C.isClosure_base.1
  LargestGaloisExtension.Space.Closure.Aut.exists_res (Ω := ⟨_, C.isClosure_base, E⟩)
    ⟨C.move t g, t.1, C.move_mem t g, C.move_const t g, fun s => (C.move_base t g (C.auxiliary_comparison (C.old.mem s))).trans (C.act_original _ s)⟩ N

theorem exists_ht (h : C.field B) {ε : ℝ} (pos : 0 < ε) :
    ∃ A c, C.field A ∧ dist B A < ε ∧ ∀ t g, Bdl (C.move t g A) ∧ ht (C.move t g A) ≤ c * Real.exp t.1 := by
  obtain ⟨⟨Z, N⟩, m⟩ := (Maass.Legs.eventually_mem_covers C.isClosure_base h).exists
  obtain ⟨A, a, d, c, k⟩ := GaussianFoundations.Integers.Twist.exists_finiteHeight N m pos
  refine ⟨A, c, C.cover_le N a, d, fun t g => ?_⟩
  obtain ⟨u, p, e⟩ := C.exists_restriction N t g
  exact p ▸ e a ▸ k u

theorem distant (a : C.field A) (b : C.field B) :
    ∃ r, Tendsto (fun p : LogLeg × C.G => rk (A ⊓ C.move p.1 p.2 B)) (Filter.comap Prod.fst remote) (𝓝 r) := by
  obtain ⟨⟨Z, N⟩, a, b⟩ := ((Maass.Legs.eventually_mem_covers C.isClosure_base a).and (Maass.Legs.eventually_mem_covers C.isClosure_base b)).exists
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := GaussianFoundations.Integers.CoversAreCurves.out N
  obtain ⟨y, h⟩ := (Rules.distant_inf R.curve (R.alg a) (R.alg b)).exists
  choose u p e using C.exists_restriction N
  refine ⟨_, (h.comp (f := fun p : LogLeg × C.G => u p.1 p.2) ?_).congr fun q => ?_⟩
  · exact (tendsto_comap_iff.2 (((tendsto_remote.1 tendsto_comap).mono_right atTop_le_cocompact).congr fun q : LogLeg × C.G => (p q.1 q.2).symm)).mono_right
      (comap_cocompact_le Z.continuous_pos)
  · simp only [Function.comp, R.tr_ext b, e _ _ b, ← Hom.map_inf, Emb.rk_eq]
end

namespace IsFunction
variable {C} {a b : LogLeg → C.G → L.Sub ι}

theorem mono {F' : SubField L} (h : C.IsFunction F a) (l : F ≤ F') : C.IsFunction F' a :=
  ⟨h.1, fun ε p => have ⟨κ, i, f, A, B, x, y, d⟩ := h.2 ε p; ⟨κ, i, f, A, B, x, l y, d⟩⟩

theorem algebraic [C.Has F] (h : C.IsFunction F a) : C.IsFunction C.field a := h.mono (Has.le (C := C))

theorem of_near (o : ∃ S : Set Site, S.Countable ∧ ∀ t g, On S (a t g))
    (h : ∀ ε > 0, ∃ b, C.IsFunction F b ∧ ∀ᶠ t in remote, ∀ g, dist (a t g) (b t g) ≤ ε) : C.IsFunction F a := by
  refine ⟨o, fun ε p => ?_⟩
  obtain ⟨b, k, d⟩ := h _ (half_pos p)
  obtain ⟨κ, i, f, A, B, x, y, d'⟩ := k.2 _ (half_pos p)
  exact ⟨κ, i, f, A, B, x, y, by filter_upwards [d, d'] with t d d' g; linarith [dist_triangle (a t g) (b t g) ((A ⊓ C.act t (C.gal g B)).map f), d g, d' g]⟩

theorem const (h : C.field A) : C.IsFunction F fun _ _ => A :=
  ⟨(exists_on A).imp fun _ h => ⟨h.1, fun _ _ => h.2⟩, fun ε p => ⟨ι, ‹_›, 1, A, ⊤, h, F.top, by simp [p.le]⟩⟩

theorem top : C.IsFunction F fun _ _ => (⊤ : L.Sub ι) := const C.field.top

theorem map (h : C.IsFunction F a) (m : Mat ι κ) : C.IsFunction F fun t g => (a t g).map m :=
  ⟨h.1.imp fun _ h => ⟨h.1, fun t g => Class.map _ (h.2 t g)⟩, fun ε p => have ⟨κ, i, f, A, B, x, y, d⟩ := h.2 ε p
    ⟨κ, i, m.comp f, A, B, x, y, d.mono fun t d g => by rw [← Lin.Sub.map_map]; exact (dist_map_le ..).trans (d g)⟩⟩

variable [C.Has F]

theorem move (h : F B) : C.IsFunction F fun t g => C.move t g B :=
  ⟨(exists_on B).imp fun _ o => ⟨o.1, fun t g => (C.move t g).on (Has.le (C := C) h) o.2⟩,
    fun ε p => ⟨ι, ‹_›, 1, ⊤, B, C.field.top, h, by simp [p.le, move_apply]⟩⟩

theorem prod {b : LogLeg → C.G → L.Sub κ} (h : C.IsFunction F a) (k : C.IsFunction F b) : C.IsFunction F fun t g => (a t g).prod (b t g) := by
  obtain ⟨S, c, o⟩ := h.1; obtain ⟨S', c', o'⟩ := k.1
  refine ⟨⟨_, c.union c', fun t g => Class.prod _ (On.inl (o t g)) (On.inr (o' t g))⟩, fun ε p => ?_⟩
  obtain ⟨μ, _, f, A, B, x, y, d⟩ := h.2 _ (half_pos p)
  obtain ⟨μ', _, f', A', B', x', y', d'⟩ := k.2 _ (half_pos p)
  refine ⟨μ ⊕ μ', inferInstance, .pair (f.comp .fst) (f'.comp .snd), A.prod A', B.prod B', Class.prod _ x x', Class.prod _ y y', ?_⟩
  filter_upwards [d, d'] with t d d' g
  have e (B : L.Sub μ) (B' : L.Sub μ') :
      (A.prod A' ⊓ B.prod B').map (.pair (f.comp .fst) (f'.comp .snd)) = ((A ⊓ B).map f).prod ((A' ⊓ B').map f') := by
    ext z
    simp only [Lin.Sub.mem_map, Lin.Sub.mem_inf, Lin.Sub.mem_prod]
    constructor
    · rintro ⟨x, h, rfl⟩; exact ⟨⟨_, ⟨h.1.1, h.2.1⟩, by simp⟩, _, ⟨h.1.2, h.2.2⟩, by simp⟩
    · rintro ⟨⟨x, h, e⟩, x', h', e'⟩
      exact ⟨Sum.elim x x', ⟨⟨h.1, h'.1⟩, h.2, h'.2⟩, by ext (i | i) <;> simp [e, e']⟩
  rw [← move_apply, (C.move t g).map_prod (Has.le (C := C) y) (Has.le (C := C) y'), e]
  exact (dist_inf_inf ..).trans ((add_le_add ((dist_comap_le ..).trans (d g)) ((dist_comap_le ..).trans (d' g))).trans (by simp))

theorem comap (h : C.IsFunction F a) (m : Mat κ ι) : C.IsFunction F fun t g => (a t g).comap m := by
  refine ⟨h.1.imp fun _ h => ⟨h.1, fun t g => Class.comap _ (h.2 t g)⟩, fun ε p => ?_⟩
  obtain ⟨μ, _, f, A, B, x, y, d⟩ := h.2 ε p
  refine ⟨μ ⊕ κ, inferInstance, .snd, A.comap .fst ⊓ ker (f.comp .fst - m.comp .snd), B.comap .fst, by in_class, F.comap y, d.mono fun t d g => ?_⟩
  rw [← move_apply, (C.move t g).map_comap _ (Has.le (C := C) y)]
  convert (dist_comap_le m _ _).trans (d g) using 2
  ext z
  simp only [Lin.Sub.mem_map, Lin.Sub.mem_inf, Lin.Sub.mem_comap, Lin.Sub.mem_bot, Mat.sub_app, Mat.comp_app, sub_eq_zero]
  exact ⟨by rintro ⟨x, h, rfl⟩; exact ⟨_, ⟨h.1.1, h.2⟩, h.1.2⟩, fun ⟨x, h, e⟩ => ⟨Sum.elim x z, by simpa [e, move_apply] using h, by simp⟩⟩

theorem inf (h : C.IsFunction F a) (k : C.IsFunction F b) : C.IsFunction F fun t g => a t g ⊓ b t g := by
  convert (h.prod k).comap (.pair (1 : Mat ι ι) 1) using 3; ext; simp

protected theorem perm (h : C.IsFunction F a) (π) : C.IsFunction F fun t g => perm π (a t g) := by
  obtain ⟨S, c, o⟩ := h.1
  refine ⟨⟨_, c.image π, fun t g => On.image (o t g) π⟩, fun ε p => ?_⟩
  obtain ⟨μ, i, f, A, B, x, y, d⟩ := h.2 ε p
  refine ⟨μ, i, f, _, _, C.field.perm_mem π x, F.perm_mem π y, d.mono fun t d g => ?_⟩
  rw [← move_apply, (C.move t g).map_perm _ (Has.le (C := C) y), ← Hom.map_inf, ← Hom.map_map, Emb.dist_eq]
  exact d g

end IsFunction

variable (F) in
def functions [C.Has F] : Families fun _ : LogLeg × C.G => L :=
  ⟨fun a => C.IsFunction F fun t g => a (t, g), .top, .inf, fun h => h.map _, fun h => h.comap _⟩

namespace IsFunction
variable {C} [C.Has F] {a b : LogLeg → C.G → L.Sub ι} {ε : ℝ}

theorem sup (h : C.IsFunction F a) (k : C.IsFunction F b) : C.IsFunction F fun t g => a t g ⊔ b t g :=
  (C.functions F).sup (X := ↿a) (Y := ↿b) h k

theorem tens {b : LogLeg → C.G → L.Sub κ} (h : C.IsFunction F a) (k : C.IsFunction F b) : C.IsFunction F fun t g => (a t g).tens (b t g) :=
  (C.functions F).tens (X := ↿a) (Y := ↿b) h k

theorem pi {a : LogLeg → C.G → α → L.Sub ι} (h : ∀ i, C.IsFunction F (a · · i)) : C.IsFunction F fun t g => .pi (a t g) :=
  (C.functions F).pi (X := fun p => a p.1 p.2) h

theorem translate (h : C.IsFunction F a) (s : LogLeg) (γ : C.G) (z : s.2.2 = 0) : C.IsFunction C.field fun t g => a (s + t) (γ * g) := by
  refine ⟨h.1.imp fun _ h => ⟨h.1, fun _ _ => h.2 ..⟩, fun ε p => ?_⟩
  obtain ⟨μ, i, f, A, B, x, y, d⟩ := h.algebraic.2 ε p
  refine ⟨μ, i, f, A, _, x, C.move_mem s γ y, (((tendsto_remote (σ := (s + ·))).2 (tendsto_atTop_add_const_left _ s.1 tendsto_comap)).eventually d).mono fun t d g => ?_⟩
  rw [← move_apply, C.move_move _ _ _ _ y]; exact d _

theorem mul_left (h : C.IsFunction F a) (γ : C.G) : C.IsFunction C.field fun t g => a t (γ * g) := by simpa using h.translate 0 γ rfl

theorem uniform (h : C.IsFunction F a) (pos : 0 < ε) :
    ∃ δ > 0, ∃ V ∈ 𝓝 (1 : C.G), ∀ᶠ t in remote, ∀ s, ‖s‖ < δ → ∀ γ ∈ V, ∀ g, dist (a (s + t) (γ * g)) (a t g) ≤ ε := by
  have p : 0 < ε / 4 := by positivity
  obtain ⟨μ, i, f, A, B, x, y, d⟩ := h.algebraic.2 _ p
  obtain ⟨δ, q, k⟩ := Metric.eventually_nhds_iff.1 ((Metric.tendsto_nhds.1 ((C.continuous_act y).tendsto 0) _ p).and
    ((continuous_snd.snd.tendsto (0 : LogLeg)).eventually (p := (· = 0)) (by simp)))
  obtain ⟨T, d⟩ := eventually_remote.1 d
  refine ⟨δ, q, _, Metric.tendsto_nhds.1 ((C.gal.continuous y).tendsto 1) _ p, ((eventually_ge_atTop (T + δ)).comap Prod.fst).mono fun t l s hs γ (v : dist (C.gal γ B) (C.gal 1 B) < ε / 4) g => ?_⟩
  have e : dist (C.move (s + t) (γ * g) B) (C.move t g B) ≤ ε / 4 + ε / 4 := by
    rw [← C.move_move _ _ _ _ y (@k s (by simpa)).2, (C.move t g).dist_eq (C.move_mem _ _ y) y]
    refine (dist_triangle _ (C.act s B) _).trans (add_le_add ?_ (by simpa [C.act_zero y] using (@k s (by simpa)).1.le))
    rw [move_apply, (C.act _).dist_eq (C.gal.mem _ y) y]; rw [C.gal.one_apply y] at v; exact v.le
  have d₁ := d (s + t) (by rw [Prod.fst_add]; linarith [abs_lt.1 ((norm_fst_le s).trans_lt hs) |>.1]) (γ * g)
  have d₂ := d t (by linarith) g
  rw [dist_comm] at d₂
  refine (dist_triangle4 ..).trans ((add_le_add_three d₁ ((dist_map_le ..).trans ((dist_inf_inf ..).trans (add_le_add_right e _))) d₂).trans ?_)
  rw [dist_self]; linarith

theorem exists_leaves [Large L] (h : C.IsFunction F a) (pos : 0 < ε) : ∃ (κ : Type) (_ : Finite κ) (f : Mat κ ι) (A B : L.Sub κ) (c : ℝ),
    C.field A ∧ C.field B ∧ (∀ t g, Bdl (C.move t g A) ∧ ht (C.move t g A) ≤ c * Real.exp t.1) ∧
      (∀ t g, Bdl (C.move t g B) ∧ ht (C.move t g B) ≤ c * Real.exp t.1) ∧ ∀ᶠ t in remote, ∀ g, dist (a t g) ((A ⊓ C.move t g B).map f) ≤ ε := by
  have p : 0 < ε / 3 := by positivity
  obtain ⟨μ, i, f, A, B, x, y, d⟩ := h.algebraic.2 _ p
  obtain ⟨A', c, x', e, k⟩ := C.exists_ht x p
  obtain ⟨B', c', y', e', k'⟩ := C.exists_ht y p
  refine ⟨μ, i, f, A', B', max c c', x', y', fun t g => (k t g).imp_right (·.trans (by gcongr; simp)),
    fun t g => (k' t g).imp_right (·.trans (by gcongr; simp)), d.mono fun t d g => ?_⟩
  rw [← (C.move t g).dist_eq y y'] at e'
  exact (dist_triangle ..).trans ((add_le_add (d g) ((dist_map_le ..).trans ((dist_inf_inf ..).trans (add_le_add e.le e'.le)))).trans (by linarith))

theorem exists_ht [Large L] (h : C.IsFunction F a) (pos : 0 < ε) :
    ∃ c, ∀ᶠ t in remote, ∀ g, ∃ X, C.field X ∧ Bdl X ∧ ht X ≤ c * Real.exp t.1 ∧ dist (a t g) X ≤ ε := by
  obtain ⟨μ, _, f, A, B, c, x, y, k, k', d⟩ := h.exists_leaves pos
  obtain ⟨b, l⟩ := k 0 1
  rw [C.move_zero _ x, C.gal.one_apply x] at b l
  refine ⟨2 * c, (d.and ((eventually_ge_atTop 0).comap Prod.fst)).mono fun t d g => ?_⟩
  have b' := Bdl.inf b (k' t g).1
  refine ⟨_, C.field.map (C.field.inf x (C.move_mem t g y)), Bdl.map b', (ht_map_le f b').trans ((ht_inf_le b (k' t g).1).trans ?_), d.1 g⟩
  rw [Prod.fst_zero, Real.exp_zero] at l
  nlinarith [(k' t g).2, ht_nonneg b, Real.one_le_exp d.2]

end IsFunction
end RankTwoForms.Arithmetic.Closure
