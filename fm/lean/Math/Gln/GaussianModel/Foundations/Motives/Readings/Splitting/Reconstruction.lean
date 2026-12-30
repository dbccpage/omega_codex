import Gln.GaussianModel.Foundations.Motives.Readings.Splitting.GradedLimits
import Gln.GaussianModel.Foundations.Motives.Readings.Splitting.Conditioning

noncomputable section
namespace GaussianFoundations.Motives.Split
open Filter Topology MeasureTheory ProbabilityTheory GaussianFoundations.Flag Finsupp
variable {L K : Lin} [World L] [World K] {ℓ : ℕ}

structure Even (L : Lin) [World L] (ℓ : ℕ) extends SitedCharts L ℓ Site where
  site_eq : site = .refl _
  perm_q (g : Equiv.Perm Site) (ξ t) : perm g (q ξ t) = q (ξ.equivMapDomain g) t
  perm_graph_gate {γ δ : Gate Site (Fin ℓ)} (g : Equiv.Perm Site) : (∀ x, δ.1 x ∘ g = γ.1 (x ∘ g)) → perm g (Aut.graph (gate γ)) = Aut.graph (gate δ)

def tail (t : ℝ) : ℝ := (gaussianReal 0 1).real (.Ici t)

theorem tail_neg (t) : tail (-t) = 1 - tail t := by
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  rw [tail, tail, ← probReal_compl_eq_one_sub measurableSet_Ici, Set.compl_Ici, measureReal_congr Iio_ae_eq_Iic]
  simpa [gaussianReal_map_neg] using map_measureReal_apply (μ := gaussianReal 0 1) measurable_neg (measurableSet_Ici (a := -t))

theorem tail_pos (t) : 0 < tail t := ENNReal.toReal_pos (fun h => by simpa using gaussianReal_absolutelyContinuous' 0 one_ne_zero h) (by simp)

theorem tendsto_tail (t) : Tendsto tail (𝓝[<] t) (𝓝 (tail t)) := (tail_left _ t).mono_left (nhdsWithin_mono _ Set.Iio_subset_Iic_self)

theorem integrable_fourth : Integrable (fun x => x ^ 4) (gaussianReal 0 1) := by
  simpa [(by decide : _root_.Even 4).pow_abs] using (memLp_id_gaussianReal' (μ := 0) (v := 1) (4 : ℕ) (by simp)).integrable_norm_pow'

namespace Loose
variable (R : Loose L ℓ ℕ) (ξ : Site →₀ ℝ) (a t : ℝ)

def gen (T : Set ℕ) : Set (End L) := {a | (∃ γ : Gate _ _, GateOn T γ.1 ∧ (R.gate γ).1.1 = a) ∨ ∃ c t, (∀ i ∉ T, c i = 0) ∧ R.proj c t = a}

theorem mono : Monotone R.gen := fun _ _ l _ => Or.imp (.imp fun _ => .imp_left (·.mono l)) fun ⟨c, t, h, e⟩ => ⟨c, t, fun i m => h i (mt (@l i) m), e⟩

theorem sends {γ c c'} (r : Relates γ c c') (t) : ∀ x ∈ R.q c t, (R.gate γ).1.1 x ∈ R.q c' t := smul_le.1 congr($(R.gate_q r) t).le

theorem comm {S T a b} (d : Disjoint S T) (h : a ∈ R.gen S) (k : b ∈ R.gen T) : Commute a b := by
  have e {S T} {γ : Gate _ _} {c : ℕ →₀ ℝ} t (d : Disjoint S T) (g : GateOn S γ.1) (z : ∀ i ∉ T, c i = 0) : Commute (R.proj c t) (R.gate γ).1.1 :=
    have z i m := z i (d.notMem_of_mem_left m)
    R.commute_proj t (R.sends (relates_self g (by simp +contextual [z]))) (R.sends (relates_self g (by simp +contextual [z])))
  obtain ⟨γ, h, rfl⟩ | ⟨c, s, h, rfl⟩ := h <;> obtain ⟨δ, k, rfl⟩ | ⟨c', t, k, rfl⟩ := k
  exacts [(commute_gates h k d).map (ofAut.comp R.gate), (e t d h k).symm, e s d.symm k h,
    R.commute_proj s (fun _ _ => R.proj_keeps _ _ _ _) fun _ _ => R.proj_keeps _ _ _ _]

theorem lies_proj : Lies R.gen ξ.support fun p => R.proj (ξ.mapDomain p) t :=
  ⟨.of_forall fun p => .inr ⟨_, t, fun i m => notMem_support_iff.1 fun k => m (by simpa using mapDomain_support k), rfl⟩,
    fun h => .of_forall fun p => by rw [mapDomain_congr (f := p ∘ _) (g := p) fun s m => congrArg p (h s m)]⟩

theorem eventually_moves {γ : Gate Site (Fin ℓ)} {I : Finset Site} (g : GateOn I γ.1) : ∀ᶠ p in apart, Moves p I γ (push p γ) :=
  let ⟨S, h⟩ := exists_push (I' := ℕ) γ; (eventually_injOn (S ∪ I)).mono fun _ i => h g (by simpa using i)

theorem lies_gen_gate_push {γ : Gate Site (Fin ℓ)} {I : Finset Site} (g : GateOn I γ.1) : Lies R.gen I fun p => (R.gate (push p γ)).1.1 :=
  ⟨(eventually_moves g).mono fun _ m => .inl ⟨_, m.gateOn_image, rfl⟩, fun {σ} h => by
    filter_upwards [(tendsto_place σ).eventually (eventually_moves g), eventually_moves g] with p a b
    rw [a.unique b fun s m => congrArg p (h s m)]⟩

def spot : ℕ ↪ Site := Infinite.natEmbedding _

def chain : ℕ → Placement → End L
  | 0, _ => 1
  | n + 1, p => R.proj ((single (spot n) a).mapDomain p) t * chain n p

def testOperatorFamilies : Set (ℕ → Placement → End L) := .range fun x : ℚ × ℚ => R.chain x.1 x.2

variable {a}

theorem rk_single (e : a ^ 2 = 1) (i) : rk (R.q (single i a) t) = tail t := by rw [← law_Ici, R.law_single, e, Real.toNNReal_one, tail]

theorem rk_chain (e : a ^ 2 = 1) (n) : ∀ᶠ p in apart, rk (R.chain a t n p).range ≤ tail t ^ n := by
  let Z n (p : Placement) := (Finset.range n).inf fun j => R.q (single (p (spot j)) a) t
  have le p x : R.chain a t n p x ∈ Z n p := by
    induction n with
    | zero => simp [Z]
    | succ n h =>
      simp only [Z, Lin.Sub.mem_finsetInf, Finset.range_add_one, Finset.forall_mem_insert, chain, mapDomain_single] at h ⊢
      exact ⟨R.proj_mem .., fun j m => R.proj_keeps _ _ _ _ (h j m)⟩
  suffices ∀ᶠ p in apart, rk (Z n p) = tail t ^ n from
    this.mono fun p e => e ▸ rk_mono (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (le p x))
  clear le
  induction n with
  | zero => simp [Z]
  | succ n h =>
    filter_upwards [h, eventually_injOn ((Finset.range (n + 1)).map spot)] with p h i
    have : GaussianFoundations.Indep (Z n p) (R.q (single (p (spot n)) a) t) := (Apart _).finsetInf fun j m => R.indep (by
      simp at m; exact .mono support_single_subset support_single_subset
        (Finset.disjoint_singleton.2 (i.ne (by simpa using m.le) (by simp) (spot.injective.ne m.ne)))) t t
    rw [pow_succ, ← h, ← R.rk_single t e, ← this.rk_inf, inf_comm]; simp [Z, Finset.range_add_one]

variable {R} (T : Transfer R.gen R.testOperatorFamilies K)

structure Images where
  e : (Site →₀ ℝ) → ℝ → End K
  to_e : ∀ ξ t, T.To (fun p => R.proj (ξ.mapDomain p) t) (e ξ t)
  on_e : ∀ ξ t, On ξ.support (e ξ t).graph
  neutral : ∀ ξ t, Neutral.HasMap (e ξ t)

namespace Images
variable {T} (E : Images T)

def Y (ξ : Site →₀ ℝ) (t : ℝ) : K.Sub Unit := (E.e ξ t).graph.comap (.pull fun _ => ())

variable {ξ t}

theorem mem_Y {x} : x ∈ E.Y ξ t ↔ E.e ξ t x = x := by simp [Y, Lin.Map.mem_graph]

theorem mem_of_to {a f} (h : T.To a f) (k : ∀ᶠ p in apart, ∀ x, a p x ∈ R.q (ξ.mapDomain p) t) (x) : f x ∈ E.Y ξ t :=
  E.mem_Y.2 congr($(T.eq (T.mul (E.to_e ξ t) h) h (k.mono fun _ => R.proj_mul _ _)) x)

theorem le {η : Site →₀ ℝ} {s} (h : ∀ p : Placement, R.q (ξ.mapDomain p) t ≤ R.q (η.mapDomain p) s) : E.Y ξ t ≤ E.Y η s := fun x m =>
  E.mem_Y.1 m ▸ E.mem_of_to (E.to_e ξ t) (.of_forall fun p _ => h p (R.proj_mem ..)) x

theorem perm_Y (g : Equiv.Perm Site) (ξ t) : perm g (E.Y ξ t) = E.Y (ξ.equivMapDomain g) t := by
  rw [Y, Hom.map_comap, T.perm_eq (R.lies_proj ξ t) (fun _ => size_zero.2 (R.neutral_proj ..)) (E.to_e ξ t) (E.to_e (ξ.equivMapDomain g) t)
    (.of_forall fun _ => by rw [equivMapDomain_eq_mapDomain, mapDomain_comp]), Y]

theorem same (s u a t) : rk (E.Y (single s a) t) = rk (E.Y (single u a) t) := by rw [← (perm (Equiv.swap s u)).rk_eq, perm_Y]; simp

theorem on_Y (ξ : Site →₀ ℝ) (t) : On ξ.support (E.Y ξ t) := Class.comap _ (E.on_e ξ t)

theorem indep {s u} (n : s ≠ u) (a b t) : GaussianFoundations.Indep (E.Y (single s a) t) (E.Y (single u b) t) :=
  On.indep (E.on_Y ..) (E.on_Y ..) (Finset.disjoint_coe.2 (.mono support_single_subset support_single_subset (Finset.disjoint_singleton.2 n)))

theorem rk_le (s) {a : ℚ} (e : (a : ℝ) ^ 2 = 1) (t) : rk (E.Y (single s a) t) ≤ tail t := by
  refine ge_of_tendsto (tendsto_tail t) (eventually_mem_nhdsWithin.mono fun u (l : u < t) => ?_)
  obtain ⟨r, l, l'⟩ := exists_rat_btwn l
  refine (rk_mono (E.le fun _ => Flag.step_le _ l'.le)).trans (le_trans ?_ (measureReal_mono (Set.Ici_subset_Ici.2 l.le)))
  refine T.test ⟨(a, r), rfl⟩ (tail_pos r).le (R.rk_chain r e) fun n => ?_
  let Z n := (Finset.range n).inf fun j => E.Y (single (spot j) a) r
  suffices ∃ f, T.To (R.chain a r n) f ∧ (∀ x ∈ Z n, f x = x) ∧ rk (Z n) = rk (E.Y (single s a) r) ^ n from
    this.imp fun f ⟨t, h, e⟩ => ⟨t, e ▸ rk_mono fun x m => Lin.Map.mem_image.2 ⟨x, trivial, h x m⟩⟩
  induction n with
  | zero => exact ⟨1, T.one, by simp [Z]⟩
  | succ n ih =>
    obtain ⟨f, t, h, e⟩ := ih
    have i : GaussianFoundations.Indep (Z n) (E.Y (single (spot n) a) r) := (Apart _).finsetInf fun j m => E.indep (spot.injective.ne (Finset.mem_range.1 m).ne) ..
    rw [show Z (n + 1) = Z n ⊓ E.Y (single (spot n) a) r by simp [Z, Finset.range_add_one, inf_comm]]
    exact ⟨_, T.mul (E.to_e ..) t, fun x m => (congrArg _ (h x m.1)).trans (E.mem_Y.1 m.2), by rw [i.rk_inf, e, E.same (spot n) s, pow_succ]⟩

theorem sup (ξ t) : E.Y ξ t ⊔ E.Y (-ξ) (-t) = ⊤ := top_le_iff.1 fun x _ => Lin.Sub.mem_sup_iff_sub.2
  ⟨_, E.mem_of_to (E.to_e ξ t) (.of_forall fun _ => R.proj_mem _ _) x, E.mem_of_to (T.sub T.one (E.to_e ξ t)) (.of_forall fun p x => by
    rw [show (-ξ).mapDomain p = -ξ.mapDomain p from map_neg (mapDomain.addMonoidHom p) ξ]; exact (R.q _).above_le _ (R.sub_mem _ t x)) x⟩

theorem rk_eq (s t) : rk (E.Y (single s 1) t) = tail t ∧ rk (E.Y (-single s 1) (-t)) = tail (-t) := by
  have a := E.rk_le s (a := 1) (by simp) t
  have b := E.rk_le s (a := -1) (by simp) (-t)
  have c := E.sup (single s 1) t ▸ rk_sup_le (E.Y (single s 1) t) (E.Y (-single s 1) (-t))
  simp at a b c; constructor <;> linarith [tail_neg t]

theorem inf (ξ η s t) : E.Y ξ s ⊓ E.Y η t ≤ E.Y (ξ + η) (s + t) := fun x m => by
  have := E.mem_of_to (ξ := ξ + η) (t := s + t) (T.mul (E.to_e ξ s) (E.to_e η t)) (.of_forall fun p x => by
    rw [mapDomain_add, R.additive]; exact inf_le_add (R.q _) (R.q _) le_rfl ⟨R.proj_mem .., R.proj_keeps _ _ _ _ (R.proj_mem ..)⟩) x
  rwa [Lin.Map.mul_apply, E.mem_Y.1 m.2, E.mem_Y.1 m.1] at this

def steps : TestsBoundedBy.Steps K where
  Y := E.Y
  neutral _ _ := Class.comap _ (E.neutral ..)
  «on» := E.on_Y
  anti _ _ _ l := E.le fun _ => Flag.step_le _ l
  inf := E.inf
  zero {t} p := le_bot_iff.1 fun x m => by
    have := T.eq (E.to_e 0 t) (T.sub T.one T.one) (.of_forall fun _ => Lin.Map.ext fun x => by
      simpa [R.additive.zero, Flag.zero_apply, p.not_ge] using R.proj_mem 0 t x)
    simpa [this] using (E.mem_Y.1 m).symm
  sup := E.sup
  smul ξ t c p := by apply le_antisymm <;> exact E.le fun _ => by rw [mapDomain_smul, R.smul _ p.le, Flag.smul_apply _ p]
  same := E.same
  fourth := ⟨spot 0, (((TestsBoundedBy.integrable_iff (R.additive.add_neg (single 0 1))).1 (R.law 0 ▸ integrable_fourth)).mul_left 2).of_nonneg_of_le
    (fun _ => sub_nonneg.2 (rk_le_one _)) fun k => by
      have a := rk_sup_add_inf (E.Y (single (spot 0) 1) (-√√k)) (E.Y (-single (spot 0) 1) (-√√k))
      rw [(E.rk_eq ..).1, (E.rk_eq ..).2] at a
      grw [inf_le_left (a := R.q _ _), R.rk_single _ (one_pow 2), rk_top, Nat.card_unique, Nat.cast_one]
      linarith [rk_le_one (E.Y (single (spot 0) 1) (-√√k) ⊔ E.Y (-single (spot 0) 1) (-√√k))]⟩
  ne := ⟨spot 0, spot 1, 1 + 1, by simp, fun h => by
    have l := rk_mono (E.inf (single (spot 0) 1) (-single (spot 1) 1) 1 1)
    have e := (E.rk_eq (spot 1) (-1)).2
    rw [neg_neg, ← single_neg] at e
    rw [h, ← single_neg, (E.indep (spot.injective.ne zero_ne_one) 1 (-1) 1).rk_inf, e, (E.rk_eq _ 1).1, rk_bot] at l
    exact l.not_gt (mul_pos (tail_pos _) (tail_pos _))⟩

theorem law_flag (s) : (E.steps.flag (single s 1)).law = gaussianReal 0 1 := by
  have e : (E.steps.raw (single s 1)).law = gaussianReal 0 1 := ext_tail _ _ fun t => (law_Ici ..).trans
    (tendsto_nhds_unique (((continuous_rk.tendsto _).comp (E.steps.tendsto ..)).congr (E.rk_eq s · |>.1)) (tendsto_tail t))
  simp [TestsBoundedBy.Steps.flag, (moments_of_law e).1, e]

end Images

include T in
theorem exists_even : Nonempty (Even K ℓ) := by
  have size (τ : Aut L) : Size τ.1.1 0 := size_zero.2 τ.2.1
  have neutral {f} (h : Size f (T.div 0)) : Neutral.HasMap f := size_zero.1 (map_zero T.div ▸ h)
  choose e t o n using fun ξ t => T.exists_to (R.lies_proj ξ t) fun _ => size_zero.2 (R.neutral_proj ..)
  have E : Images T := ⟨e, t, o, (neutral <| n · ·)⟩
  choose g t _ n using fun γ : Gate Site (Fin ℓ) => T.exists_to (R.lies_gen_gate_push (Gate.exists_finset γ).choose_spec) fun _ => size _
  have big (γ : Gate Site (Fin ℓ)) : ∀ᶠ I : Finset Site in atTop, GateOn I γ.1 :=
    let ⟨I, g⟩ := Gate.exists_finset γ; (eventually_ge_atTop I).mono fun _ l => g.mono l
  have mul (γ δ : Gate Site (Fin ℓ)) : ∀ᶠ p in apart, push p (γ * δ) = push p γ * push p δ := by
    obtain ⟨I, a, b⟩ := ((big γ).and (big δ)).exists
    filter_upwards [eventually_moves a, eventually_moves b, eventually_moves (γ := γ * δ) (a.mul b)] with p a b c using c.unique (a.mul b) (Set.eqOn_refl ..)
  let τ := toAut ⟨⟨g, T.eq (t 1) T.one ((mul 1 1).mono fun p e => by rw [mul_one, left_eq_mul] at e; simp [e])⟩,
    fun γ δ => T.eq (t _) (T.mul (t γ) (t δ)) ((mul γ δ).mono fun p e => by simp [e])⟩ (neutral <| n ·)
  have sends {γ c c'} (r : Relates γ c c') s : τ γ • E.Y c s ≤ E.Y c' s := smul_le.2 fun x m => by
    obtain ⟨I, a, l, l'⟩ := ((big γ).and ((eventually_ge_atTop c.support).and (eventually_ge_atTop c'.support))).exists
    refine E.mem_Y.1 m ▸ E.mem_of_to (T.mul (t γ) (E.to_e c s)) ?_ x
    filter_upwards [eventually_moves a, eventually_injOn I] with p a i x using R.sends (a.relates i l l' r) s _ (R.proj_mem ..)
  let S := E.steps
  let G : Gauss K Site := ⟨S.flag, S.neutral_flag, S.additive, (S.flag_smul ·), E.law_flag, id, S.on_flag⟩
  exact ⟨{
    gate := τ, q := S.flag, neutral_q := G.neutral, law_q := G.law_q, pair_q := G.pair_q, site := .refl _, site_eq := rfl
    gate_q {γ _ _} r := Flag.ext fun t => by
      simpa using S.emb_flag (Aut.emb (τ γ)) (fun t => (Aut.emb_unit ..).trans (Split.smul_eq (sends r t) (map_inv τ γ ▸ sends (Relates.inv r) t))) t
    on_q c t := by simpa using S.on_flag c t
    on_gate {γ V} k := by
      obtain ⟨I, a⟩ := Gate.exists_finset γ
      classical
      have b : GateOn ↑{s ∈ I | s ∈ V} γ.1 := ⟨fun x s m => by by_cases i : s ∈ I; exacts [k.writes x s (by simpa [i] using m), a.writes x s i], fun e s m => by
        simp at m
        exact dependsOn_inter (k := (γ.1 · s)) (fun _ _ e => a.reads e m.1) (fun _ _ e => k.reads e m.2) fun i m => e (by simpa using m)⟩
      obtain ⟨f, u, o, -⟩ := T.exists_to (R.lies_gen_gate_push b) fun _ => size _
      exact On.mono (T.eq u (t γ) (by simp) ▸ o : On _ (g γ).graph) (by simp +contextual [Set.subset_def])
    perm_q g ξ := S.emb_flag _ (E.perm_Y g ξ)
    perm_graph_gate {γ δ} σ h := by
      obtain ⟨I, a⟩ := Gate.exists_finset γ
      have m : Moves σ I γ δ := .change ⟨gateOn_univ_of_gate γ, by simp, fun x s _ => congrFun (h x) s⟩ a σ.injective.injOn
      refine T.perm_eq (R.lies_gen_gate_push a) (fun _ => size _) (t γ) (t δ) ?_
      filter_upwards [(tendsto_place σ).eventually (eventually_moves a), eventually_moves (I := I.image σ) (γ := δ) (by simpa using m.gateOn_image)] with p x y
      rw [x.unique (m.comp (by simpa using y)) (Set.eqOn_refl ..)] }⟩

end Loose
end GaussianFoundations.Motives.Split
