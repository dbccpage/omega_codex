import Gln.GaussianModel.SteinbergForms.Descent.Transport.CountableConstants

noncomputable section

namespace SteinbergForms.Descent.Transport.Tracking
open GaussianFoundations Lin.Sub Filter Topology

variable {K F F' : Lin} [Tensor K] [Tensor F] [Tensor F'] {W ι κ α : Type} [Finite ι] [Finite κ] {l : Filter W} (t : Tracking K F l) {X Y : F.Sub ι}
  {x y : W → K.Sub ι}

theorem bot : t.rel (ι := ι) ⊥ fun _ => ⊥ := by convert t.map (0 : Mat ι ι) t.top using 1 <;> ext <;> simp [eq_comm]
theorem prod {Y : F.Sub κ} {y} (p : t.rel X x) (q : t.rel Y y) : t.rel (X.prod Y) fun w => (x w).prod (y w) := t.inf (t.comap _ p) (t.comap _ q)

theorem sup (p : t.rel X x) (q : t.rel Y y) : t.rel (X ⊔ Y) fun w => x w ⊔ y w := by
  simpa only [Lin.Sub.sup_eq_map] using t.map (.fst + .snd) (t.prod p q)

section
variable {X : α → F.Sub ι} {x : α → W → K.Sub ι} {s : Finset α}

theorem finsetInf (h : ∀ a, t.rel (X a) (x a)) : t.rel (s.inf X) fun w => s.inf (x · w) := by
  induction s using Finset.cons_induction with
  | empty => exact t.top
  | cons a s _ k => simpa only [Finset.inf_cons] using t.inf (h a) k

theorem finsetSup (h : ∀ a, t.rel (X a) (x a)) : t.rel (s.sup X) fun w => s.sup (x · w) := by
  induction s using Finset.cons_induction with
  | empty => exact t.bot
  | cons a s _ k => simpa only [Finset.sup_cons] using t.sup (h a) k

theorem inter [Finite α] (h : ∀ a, t.rel (X a) (x a)) : t.rel (inter X) fun w => inter (x · w) := t.finsetInf h
theorem pi [Finite α] (h : ∀ a, t.rel (X a) (x a)) : t.rel (.pi X) fun w => .pi (x · w) := t.inter fun a => t.comap _ (h a)

end

theorem pow {X : F.Sub Unit} {x} (p : t.rel X x) : t.rel (X.pow ι) fun w => (x w).pow ι := t.inter fun _ => t.comap _ p

theorem tens {Y : F.Sub κ} {y} (p : t.rel X x) (q : t.rel Y y) : t.rel (X.tens Y) fun w => (x w).tens (y w) :=
  t.inf (t.inter fun _ => t.comap _ p) (t.pi fun _ => q)

theorem exc (p : t.rel X x) (q : t.rel Y y) : Tendsto (fun w => exc (x w) (y w)) l (𝓝 (exc X Y)) := (t.rk (t.sup p q)).sub (t.rk q)
theorem dist (p : t.rel X x) (q : t.rel Y y) : Tendsto (fun w => dist (x w) (y w)) l (𝓝 (dist X Y)) := (t.exc p q).add (t.exc q p)

def within (R : W → Class K) : Class F :=
  ⟨fun X => ∃ x, t.rel X x ∧ ∀ w, R w (x w), ⟨_, t.top, fun w => (R w).top⟩, fun ⟨_, p, a⟩ ⟨_, q, b⟩ => ⟨_, t.inf p q, fun w => (R w).inf (a w) (b w)⟩,
    fun ⟨_, p, a⟩ => ⟨_, t.map _ p, fun w => (R w).map (a w)⟩, fun ⟨_, p, a⟩ => ⟨_, t.comap _ p, fun w => (R w).comap (a w)⟩⟩

theorem within_of_closure {R : W → Class K} (p : t.rel X x) (h : X ∈ closure {Y | t.within R Y}) : t.within R X := by
  obtain ⟨N, top⟩ := t.unbounded
  choose y m d using fun w => (Metric.infDist_lt_iff (s := {Y | R w Y}) (x := x w) ⟨⊤, (R w).top⟩).1 (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := N w)))
  refine ⟨y, t.near fun ε pos => ⟨X, x, p, by simp [pos.le], ?_⟩, m⟩
  obtain ⟨Z, ⟨z, q, k⟩, near⟩ := Metric.mem_closure_iff.1 h ε pos
  filter_upwards [((t.dist p q).add (tendsto_one_div_add_atTop_nhds_zero_nat.comp top)).eventually_le_const (by simpa : _ < ε)] with w h
  rw [dist_comm]; exact (d w).le.trans ((add_le_add_left (Metric.infDist_le_dist_of_mem (k w)) _).trans h)

def through {D : Class F'} (c : D.Closed) (φ : PartialRankEmbedding D F) : Tracking K F' l where
  rel X x := D X ∧ t.rel (φ X) x
  top := ⟨D.top, by simpa using t.top⟩
  inf p q := ⟨D.inf p.1 q.1, φ.map_inf p.1 q.1 ▸ t.inf p.2 q.2⟩
  map f _ _ p := ⟨D.map p.1, φ.map_map f p.1 ▸ t.map f p.2⟩
  comap f _ _ p := ⟨D.comap p.1, φ.map_comap f p.1 ▸ t.comap f p.2⟩
  rk p := φ.rk_eq p.1 ▸ t.rk p.2
  near {_ _ X _} h :=
    have m : D X := c.of_dist fun _ pos => let ⟨Y, _, p, d, _⟩ := h _ (half_pos pos); ⟨Y, p.1, by linarith⟩
    ⟨m, t.near fun ε pos => let ⟨_, y, p, d, e⟩ := h ε pos; ⟨_, y, p.2, by rwa [φ.dist_eq m p.1], e⟩⟩
  unbounded := t.unbounded

end SteinbergForms.Descent.Transport.Tracking
