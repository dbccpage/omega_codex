import Gln.GaussianModel.SteinbergForms.Canonical.Forms.DiagonalsAndUnits
import Gln.GaussianModel.SteinbergForms.Canonical.Forms.ChartForms

noncomputable section
namespace SteinbergForms.Canonical.Forms.ChartWithDepth
open GaussianFoundations RankTwoForms Filter Topology Finset
open GaussianFoundations.Laurent (Lies lies_pi)

variable {m : ℕ} {a b c : Type} [Fintype a] [Fintype b] [Fintype c] {τ} (C : ChartWithDepth m τ) {w w' : Width}

def wide (w : Width) : AddSubgroup (ℕ → C.strict) where
  carrier := {f | ∀ δ > 0, ∀ᶠ k in 𝒰, f k ∈ form (w + dg δ)}
  zero_mem' := by simp
  add_mem' h k δ p := ((h δ p).and (k δ p)).mono fun _ h => add_mem h.1 h.2
  neg_mem' h := by simpa using h

theorem wide_mono : Monotone C.wide := fun _ _ l _ h δ p => (h δ p).mono fun _ h => widen h (by gcongr)
theorem const_wide {f : C.strict} (h : f ∈ form w) : (fun _ => f) ∈ C.wide w := fun _ _ => .of_forall fun _ => widen h

theorem mul_wide {f g} (h : f ∈ C.wide w) (k : g ∈ C.wide w') : f * g ∈ C.wide (w + w') :=
  fun _ p => ((h _ (half_pos p)).and (k _ (half_pos p))).mono fun _ h => mul_form h.1 h.2

def bounded : Subring (ℕ → C.strict) where
  carrier := {f | ∃ w, f ∈ C.wide w}
  zero_mem' := ⟨0, zero_mem _⟩
  one_mem' := ⟨0, C.const_wide one_form⟩
  neg_mem' h := h.imp fun _ => neg_mem
  add_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, add_mem (C.wide_mono le_sup_left h) (C.wide_mono le_sup_right k)⟩
  mul_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, C.mul_wide h k⟩

instance : Filtered C.bounded :=
  ⟨fun w => (C.wide w).comap C.bounded.subtype.toAddMonoidHom, fun _ _ l _ => (C.wide_mono l ·), C.const_wide one_form, C.mul_wide, (·.2)⟩

instance : Nonempty C.bounded := ⟨0⟩

@[fun_prop] theorem bdd_len (v) (f : ℕ → Matrix a b C.strict) : Bdd fun k => C.strictLen.len v (f k) := .of_mem fun _ => ⟨Len.nonneg .., Len.le_source ..⟩

def term (k : ℕ) : C.bounded →+* C.strict := (Pi.evalRingHom _ k).comp C.bounded.subtype

def boundedLen : Len m C.bounded where
  len v f := ultrafilterLimitMean 𝒰 fun k => C.strictLen.len v (f.map (C.term k))
  left _ _ _ := (ultrafilterLimitMean 𝒰).mono fun k => by rw [Matrix.map_mul]; apply Len.left
  right {_ _ _ _ _ _ v u} g f h := le_of_forall_pos_le_add fun ε e => by
    obtain ⟨δ, p, l⟩ := (small (f := fun t => size m (u · + dg t) - size m u) (g := fun _ => ε) (by simpa)).pos
    refine le_of_tendsto_of_tendsto (tendsto_ultrafilterLimitMean 𝒰 _) ((tendsto_ultrafilterLimitMean 𝒰 _).add_const ε) ?_
    filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => h i j δ p] with k h
    rw [Matrix.map_mul]
    exact (C.strictLen.right (u := (u · + dg δ)) _ fun i j => widen (h i j)).trans ((Len.len_le_len_add_size_sub _ (v := u) _ fun _ => by widths).trans (by gcongr))
  blocks v u f g h := by
    have e k := C.strictLen.blocks v u (f.map (C.term k)) (g.map (C.term k)) (h.map (C.term k))
    rw [← Weight.map_add]; constructor <;> exact (ultrafilterLimitMean 𝒰).mono fun k => by simp [Matrix.fromBlocks_map, e k]
  unit := by simp

theorem tendsto_len (v) (f : Matrix a b C.bounded) : Tendsto (fun k => C.strictLen.len v (f.map (C.term k))) 𝒰 (𝓝 (C.boundedLen.len v f)) := tendsto_ultrafilterLimitMean _ _

def toSeq : C.bounded →+* C.seq := (RingHom.pi fun k => C.strict.subtype.comp (C.term k)).codRestrict _ fun f =>
  ⟨lies_pi.2 fun k => lies_sub.2 (Laurent.Nominal.lies (f.1 k)), fun _ _ => eventually_curry_iff.2 (.of_forall fun k => (C.low_strict (f.1 k)).mono fun _ h => h.mono)⟩

def toFn : C.bounded →+* C.Fn := C.cls.comp C.toSeq

theorem le_boundedLen (v) (x : C.bounded) : vol m v * C.norm (C.toFn x) ≤ C.boundedLen.row v fun _ : Unit => x := le_of_mul_le_mul_right
  ((mul_assoc ..).trans_le <| le_of_tendsto_of_tendsto' ((C.tendsto_norm _).const_mul _) ((C.tendsto_len ..).mul_const _) fun k => C.le_strictLen v (x.1 k)) C.pos

theorem boundedLen_rel (v) {f : Matrix a b C.bounded} {r : Matrix c b C.bounded} (h : ∀ i j, f.fromRows r i j ∈ form w) :
    C.boundedLen.rel (fun _ => v) f r ≤ vol m (v + w) * C.gauss.rel (fun _ => 0) (f.map C.toFn) (r.map C.toFn) := by
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun t => vol m (v + (w + dg t)) * C.gauss.rel (fun _ => 0) (f.map C.toFn) (r.map C.toFn))
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun δ p => le_of_mul_le_mul_right ?_ C.pos)
  rw [mul_assoc, Len.rel.eq_1 C.gauss, sub_mul, ← Matrix.fromRows_map]
  refine le_of_tendsto_of_tendsto (((C.tendsto_len ..).sub (C.tendsto_len ..)).mul_const _)
    (((C.tendsto_gauss ((f.fromRows r).map C.toSeq)).sub (C.tendsto_gauss (r.map C.toSeq))).const_mul _) ?_
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => h i j δ p] with k h
  have := C.strictLen_rel (f := f.map (C.term k)) (r := r.map (C.term k)) v (Sum.rec (h <| .inl ·) (h <| .inr ·))
  rwa [Len.rel, ← Matrix.fromRows_map] at this

theorem solve_bounded (w x v) (y : b → C.bounded) : ∃ c ∈ form w, ∃ u : b → C.bounded, (∀ j, u j ∈ form v) ∧ C.toFn (x * c) = C.toFn (y ⬝ᵥ u) ∧
    vol m w + C.boundedLen.row v y ≤ C.boundedLen.len (Option.elim · w fun _ => v) (.of fun (_ : Unit) (j : Option b) => j.elim x y) + vol m w * C.norm (C.toFn c) := by
  choose c hc u hu z l using fun k => C.solve_strict w (x.1 k) v (y · |>.1 k)
  replace hc : c ∈ C.wide w := fun _ _ => .of_forall fun k => widen (hc k)
  replace hu j : (u · j) ∈ C.wide v := fun _ _ => .of_forall fun k => widen (hu k j)
  refine ⟨⟨c, _, hc⟩, hc, fun j => ⟨_, _, hu j⟩, hu, ?_, ?_⟩
  · rw [← sub_eq_zero, ← map_sub]
    exact C.eq_zero (nonpos_of_mul_nonpos_left (le_of_tendsto' (C.tendsto_norm _) fun k => (z k).le.trans' (congrArg _ (by simp [toSeq, term, dotProduct])).le) C.pos)
  rw [← mul_div_cancel_right₀ (C.norm _) C.pos.ne']
  exact le_of_tendsto_of_tendsto' ((C.tendsto_len ..).const_add _) ((C.tendsto_len ..).add (((C.tendsto_norm _).div_const _).const_mul _)) fun k =>
    (l k).trans (add_le_add_left (Len.sub _ id id (by rintro _ (_ | _) <;> rfl)) _)

theorem lim_bounded {f : ℝ → C.bounded} {x : ℝ → C.Fn} (h : ∀ ε > 0, f ε ∈ form (w + dg ε) ∧ C.toFn (f ε) = x ε) :
    ∀ᶠ n in slow, ∃ d ∈ form w, (∀ k, C.term k d = C.term k (f (tiny (n k)))) ∧ C.lim n x = C.toFn d := by
  filter_upwards [C.lim_cls (C.toSeq ∘ f) (eventually_mem_nhdsWithin.mono (h · · |>.2)),
    all_pos (l := slow) (P := fun δ n => ∀ᶠ k in 𝒰, (f (tiny (n k))).1 k ∈ form (w + dg δ)) (fun δ p => slowly (P := fun n k => (f (tiny n)).1 k ∈ form (w + dg δ)) <|
      (tendsto_tiny.eventually (Ioo_mem_nhdsGT (half_pos p))).mono fun n ⟨z, l⟩ => ((h _ z).1 _ (half_pos p)).mono fun _ h => widen h)
      fun l h => h.mono fun _ h => widen h] with n ⟨d, e, q⟩ k
  exact ⟨⟨_, _, k⟩, k, fun _ => rfl, q.trans (congrArg _ (Subtype.ext e))⟩

theorem lim_unit {x : ℝ → C.Fn} (h : ∀ ε > 0, IsUnit (x ε)) : ∀ᶠ n in slow, IsUnit (C.lim n x) :=
  (C.lim_full (eventually_mem_nhdsWithin.mono fun ε p => (sub_le_self _ p.le).trans (by simpa using C.norm_mul 1 (x ε) (h ε p).unit⁻¹.1))).mono fun _ h => C.isUnit h.ge

abbrev ore : Ore C.bounded C.Fn where
  φ := C.toFn
  ore {c s w} hc unit hs := by
    choose d hd u hu e l using fun δ => C.solve_bounded (0 + dg δ) s (w + dg δ) fun _ : Unit => c
    refine slow.eventually_const.1 ?_
    filter_upwards [C.lim_bounded fun δ _ => ⟨hd δ, rfl⟩, C.lim_bounded fun δ _ => ⟨hu δ (), rfl⟩, C.lim_ops (fun _ => C.toFn s) (C.toFn <| d ·),
      C.lim_ops (fun _ => C.toFn c) (C.toFn <| u · ()), C.lim_const (z := C.toFn s) (.of_forall fun _ => rfl), C.lim_const (z := C.toFn c) (.of_forall fun _ => rfl),
      C.lim_unit (x := (C.toFn <| d ·)) fun δ p => C.isUnit <| by
        have := l δ; have v := vol_nonneg m (w + dg δ)
        grw [← C.le_boundedLen, ← C.norm_mul 1 (C.toFn c) unit.unit⁻¹.1, Len.le_target _ (f := .of fun (_ : Unit) (j : Option Unit) => j.elim s fun _ => c)
          (u := fun _ => w + dg δ) fun _ j => by cases j; exacts [widen hs, widen hc]] at this
        simp at this; nlinarith [vol_pos (m := m) (w := dg δ) fun _ => p]] with n ⟨D, hD, _, p⟩ ⟨U, hU, _, q⟩ i j k o v
    refine ⟨D, hD, p ▸ v, U, hU, ?_⟩
    rw [← p, ← q, ← k, ← o, ← i.2, ← j.2]; congr 1; ext δ; simpa [dotProduct] using e δ

abbrev Form : Type := C.ore.ring

theorem norm_unit (x : C.Fn) {c} (h : IsUnit c) : C.norm (x * c) = C.norm x :=
  le_antisymm (by simpa using C.norm_mul 1 x c) (by simpa [mul_assoc] using C.norm_mul 1 (x * c) h.unit⁻¹.1)

theorem exists_len : ∃ M : Len m C.Form, ∀ {a b : Type} [Fintype a] [Fintype b] (v) {f : Matrix a b C.Form} {s : Matrix a b C.bounded}, ∀ c ∈ C.ore.den,
    (∀ i j, f i j * C.ore.map c = C.ore.map (s i j)) → M.len v f = C.boundedLen.len v s := by
  refine C.boundedLen.exists_extend C.ore.map C.ore.den Ore.Frac.of (fun x z v => ?_) (fun c h => ⟨h.1, fun v => ?_, ?_⟩) fun x w h => ?_
  · simpa [show (Matrix.of fun _ _ : Unit => x).map C.toFn = 0 from Matrix.ext fun _ _ => congr($z.1)] using
      C.boundedLen_rel (f := .of fun _ _ : Unit => x) (r := (0 : Matrix Unit ..)) v (exists_width _).choose_spec.2
  · simpa using (C.norm_unit 1 h.2 ▸ one_mul (C.toFn c) ▸ C.le_boundedLen v c : vol m v * C.norm 1 ≤ _)
  · exact (C.ore.inverse (x := C.ore.map c) (.of h.1) h.2).imp fun _ h => ⟨h.1, h.2.1⟩
  · simpa only [Subtype.ext_iff] using! C.ore.clear h

def formLen : Len m C.Form := C.exists_len.choose

theorem formLen_eq (v) {f : Matrix a b C.Form} {s : Matrix a b C.bounded} {c} (h : c ∈ C.ore.den) (e : ∀ i j, f i j * C.toFn c = C.toFn (s i j)) :
    C.formLen.len v f = C.boundedLen.len v s := C.exists_len.choose_spec v c h fun i j => Subtype.ext (e i j)

theorem formLen_map (v) (s : Matrix a b C.bounded) : C.formLen.len v (s.map C.ore.map) = C.boundedLen.len v s := C.formLen_eq v (one_mem _) fun _ _ => by rw [map_one, mul_one]; rfl

theorem clear {f : Matrix a b C.Form} (h : ∀ i j, f i j ∈ form w) : ∃ c ∈ C.ore.den, ∃ s : Matrix a b C.bounded, ∀ i j, s i j ∈ form w ∧ f i j * C.toFn c = C.toFn (s i j) := by
  obtain ⟨c, d, k⟩ := C.ore.clear fun p : a × b => h p.1 p.2
  choose s e using k; exact ⟨c, d, fun i j => s (i, j), fun i j => e (i, j)⟩

theorem formLen_rel (v) {f : Matrix a b C.Form} {r : Matrix c b C.Form} (h : ∀ i j, f.fromRows r i j ∈ form w) :
    C.formLen.rel (fun _ => v) f r ≤ vol m (v + w) * C.gauss.rel (fun _ => 0) (f.map (↑)) (r.map (↑)) := by
  classical
  obtain ⟨c, d, s, e⟩ := C.clear h
  have eq {a : Type} [Fintype a] {f : Matrix a b C.Form} {s : Matrix a b C.bounded} (e : ∀ i j, f i j * C.toFn c = C.toFn (s i j)) :
      C.gauss.len (fun _ => 0) (s.map C.toFn) = C.gauss.len (fun _ => 0) (f.map (↑)) :=
    (C.gauss.le 1 (.diagonal fun _ => C.toFn c) (by tauto) (by ext; simp [e])).antisymm (C.gauss.le 1 (.diagonal fun _ => d.2.unit⁻¹.1) (by tauto) (by ext; simp [← e, mul_assoc]))
  have := C.boundedLen_rel (f := s.toRows₁) (r := s.toRows₂) (w := w) v (by simp [e])
  simp only [Len.rel, ← Matrix.fromRows_map, Matrix.fromRows_toRows] at this ⊢
  have k i j : r i j * C.toFn c = C.toFn (s.toRows₂ i j) := (e (.inr i) j).2
  rwa [C.formLen_eq _ d (e · · |>.2), C.formLen_eq _ d k, ← eq (e · · |>.2), ← eq k]

theorem formLen_le (v) {f : Matrix a b C.Form} (h : ∀ i j, f i j ∈ form w) : C.formLen.len (fun _ => v) f ≤ vol m (v + w) * C.gauss.len (fun _ => 0) (f.map (↑)) := by
  simpa using C.formLen_rel v (f := f) (r := (0 : Matrix Unit ..)) (by simpa)

theorem formLen_kernel (v) (X : Matrix a c C.Fn) {f : Matrix a b C.Form} {r : Matrix c b C.Form} (e : X * r.map Subtype.val = f.map (↑)) : C.formLen.len v f ≤ C.formLen.len v r := by
  classical
  obtain ⟨u, l⟩ := Finite.exists_le v
  refine (C.formLen.sub (f := f.fromRows r) .inl id fun _ _ => rfl).trans <| sub_nonpos.1 <| (C.formLen.rel_le (f := f) (h := r) 1 1 1 (.one l) (by simp) (by simp)).trans <|
    (C.formLen_rel u (exists_width _).choose_spec.2).trans (mul_nonpos_of_nonneg_of_nonpos (vol_nonneg ..) (sub_nonpos.2 (C.gauss.le_left (X.fromRows 1) (by simp [e]))))

theorem formLen_loss (v) {s t : b → C.Form} {y : C.Fn} (h : ∀ i, s i ∈ form w ∧ t i ∈ form w ∧ t i = y * s i) :
    C.formLen.row v s ≤ C.formLen.row v t + vol m (v + w) * (1 - C.norm y) := by
  have i := C.formLen_rel v (f := .of fun _ : Unit => s) (r := .of fun _ : Unit => t) (w := w) (by simp [h])
  have j := C.gauss.sylvester (u := fun _ => 0) (v := fun _ => 0) (.of fun _ _ : Unit => y) (C := (Matrix.of fun _ : Unit => s).map Subtype.val) (by tauto)
  have e : Matrix.of (fun _ _ : Unit => y) * (Matrix.of fun _ : Unit => s).map Subtype.val = (Matrix.of fun _ => t).map Subtype.val := by ext; simp [Matrix.mul_apply, h]
  refine (C.formLen.sub .inl id fun _ _ => rfl).trans (sub_le_iff_le_add'.1 (i.trans (mul_le_mul_of_nonneg_left ?_ (vol_nonneg ..))))
  refine (sub_le_sub_right (C.gauss.le_left (f := (Matrix.of fun _ : Unit => s).map Subtype.val) (.fromRows 1 (.of fun _ _ => y)) (by simp [e])) _).trans ?_
  simp [e, vol] at j; linarith

instance : IsInvariantSubring Laurent.Sym C.bounded := ⟨fun g _ h => h.imp fun _ h δ p => (h δ p).mono fun _ => C.smul_integral g⟩

theorem smul_bounded (g : Laurent.Sym) {f : C.bounded} (h : f ∈ form w) : g • f ∈ form w := fun δ p => (h δ p).mono fun _ => C.smul_integral g
theorem toFn_smul (g : Laurent.Sym) (f) : C.toFn (g • f) = g • C.toFn f := rfl
theorem smul_den (g : Laurent.Sym) {c} (h : c ∈ C.ore.den) : g • c ∈ C.ore.den := ⟨C.smul_bounded g h.1, h.2.map (MulSemiringAction.toRingHom _ _ g)⟩

theorem smul_frac (g : Laurent.Sym) {x} : C.ore.Frac w x → C.ore.Frac w (g • x) := fun ⟨_, d, _, h, e⟩ =>
  ⟨_, C.smul_den g d, _, C.smul_bounded g h, (smul_mul' ..).symm.trans congr(g • $e)⟩

instance : IsInvariantSubring Laurent.Sym C.ore.ring := ⟨fun g _ h => h.imp fun _ => C.smul_frac g⟩
instance : Sited C.Form := .sub _ (fun x _ => Laurent.Nominal.lies x) Sited.commute

def ofStrict : C.strict →+* C.Form := C.ore.map.comp ((Pi.constRingHom ℕ _).codRestrict _ fun f => f.2.imp fun _ => C.const_wide)

theorem ofStrict_mem {f} (h : f ∈ form w) : C.ofStrict f ∈ form w := Ore.Frac.of (C.const_wide h)

theorem len_ofStrict (v) (f : Matrix a b C.strict) : C.formLen.len v (f.map C.ofStrict) = C.strictLen.len v f :=
  (C.formLen_map v (f.map fun x => ⟨fun _ => x, x.2.imp fun _ => C.const_wide⟩)).trans (tendsto_nhds_unique (C.tendsto_len ..) tendsto_const_nhds)

instance [NeZero m] : Space C.Form m where
  ℓ := C.formLen
  γ x := C.norm x
  smul_form g _ _ := C.smul_frac g
  len_smul g v f := by
    obtain ⟨c, d, s, e⟩ := C.clear (exists_width f).choose_spec.2
    rw [C.formLen_eq v d (e · · |>.2), C.formLen_eq v (s := g • s) (C.smul_den g d) fun i j => (smul_mul' ..).symm.trans congr(g • $((e i j).2))]
    exact congrArg (ultrafilterLimitMean 𝒰) (funext fun k => C.depth_smul g v (s.map (C.term k)))
  le_row v x := by
    obtain ⟨_, c, d, s, -, e⟩ := x.2
    rw [← C.norm_unit _ d.2, e]; exact (C.le_boundedLen v s).trans (C.formLen_eq _ d fun _ _ => e).ge
  row_le v _ _ h := C.formLen_le v fun _ _ => h
  solve {b} _ w x v y := by
    obtain ⟨c, d, s, e⟩ := C.clear (exists_width (.of fun (_ : Unit) (j : Option b) => j.elim x y)).choose_spec.2
    obtain ⟨z, hz, u, hu, eq, l⟩ := C.solve_bounded w (s () none) v (s () <| some ·)
    refine ⟨C.ore.map (c * z), .of (mul_form d.1 hz), fun j => C.ore.map (c * u j), fun j => .of (mul_form d.1 (hu j)), Subtype.ext ?_, ?_⟩
    · simpa [dotProduct, ← (e _ _).2, mul_assoc] using eq
    rw [Len.row, C.formLen_eq _ d (e · · |>.2), C.formLen_eq _ d (f := .of fun _ => y) fun i j => (e i (some j)).2]
    exact l.trans (add_le_add (Len.sub _ id id (by rintro _ (_ | _) <;> rfl))
      (mul_le_mul_of_nonneg_left (by simpa [← mul_assoc] using C.norm_mul d.2.unit⁻¹.1 (C.toFn c * C.toFn z) 1) (vol_nonneg ..)))
  toric := C.monomials.toric.map C.ofStrict C.ofStrict_mem (fun _ _ => rfl) fun v x => C.len_ofStrict v (.of fun _ => x)

theorem lim_form {x : ℝ → Matrix a b C.Form} (v) (h : ∀ ε > 0, ∀ i j, x ε i j ∈ form (w + dg ε)) : ∀ᶠ n in slow, ∃ y : Matrix a b C.Form,
    (∀ i j, y i j ∈ form w ∧ y i j = C.lim n (x · i j)) ∧ Tendsto (fun n => C.formLen.len v (x (tiny n))) 𝒰 (𝓝 (C.formLen.len v y)) := by
  choose! c d s hs e using fun ε p => C.clear (h ε p)
  have t : Tendsto (fun n => C.formLen.len v (x (tiny n))) 𝒰 _ := tendsto_ultrafilterLimitMean _ _ (.of_mem fun _ => ⟨Len.nonneg .., Len.le_source ..⟩)
  filter_upwards [C.lim_bounded (w := 0) fun ε p => ⟨widen (d ε p).1, rfl⟩, C.lim_unit (d · · |>.2),
    eventually_all.2 fun i => eventually_all.2 fun j => C.lim_bounded fun ε p => ⟨hs ε p i j, (e ε p i j).symm⟩,
    eventually_all.2 fun i => eventually_all.2 fun j => C.lim_ops (x · i j) (C.toFn <| c ·),
    tendsto_slow (fun n => C.formLen_eq v (d _ (tiny_pos n)) (e _ (tiny_pos n)) ▸ C.tendsto_len v (s (tiny n))) t] with n ⟨D, hD, _, p⟩ u k mul l
  choose S hS diag q using k
  replace u : IsUnit (C.toFn D) := p ▸ u
  have eq i j : C.lim n (x · i j) * C.toFn D = C.toFn (S i j) := p ▸ (mul i j).2.symm.trans (q i j)
  have f i j : C.ore.Frac w (C.lim n (x · i j)) := ⟨D, ⟨hD, u⟩, _, hS i j, eq i j⟩
  refine ⟨.of fun i j => ⟨_, _, f i j⟩, fun i j => ⟨f i j, rfl⟩, ?_⟩
  rwa [C.formLen_eq v (s := .of S) ⟨hD, u⟩ eq, tendsto_nhds_unique (C.tendsto_len v (.of S)) (l.congr fun k => congrArg _ (Matrix.ext fun i j => (diag i j k).symm))]

end SteinbergForms.Canonical.Forms.ChartWithDepth
