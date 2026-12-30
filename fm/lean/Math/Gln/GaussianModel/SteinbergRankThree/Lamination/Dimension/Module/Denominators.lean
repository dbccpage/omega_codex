import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Defs

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms ValuedField MulOpposite Filter Topology Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {p : Bop K → Prop}

theorem exists_projection (X : K.Sub Unit) : ∃ e : Bop K, (Bop.val e).range = X ∧ e.lattice = lat X ∧ ∀ a, (Bop.val a).range ≤ X → e * a = a := by
  obtain ⟨e, m, f, l⟩ := exists_proj_act (ball 0) X
  refine ⟨.mk e ⟨0, l.le.trans inf_le_left⟩, le_antisymm (fun y h => ?_) fun y h => Lin.Map.mem_image.2 ⟨y, mem_top, f y h⟩,
    l.trans (inf_comm ..), fun a h => ?_⟩
  · obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 h; exact m x
  · exact Bop.ext (Lin.Map.ext fun x => f _ (h (Lin.Map.mem_image.2 ⟨x, mem_top, rfl⟩)))

theorem exists_comp_of_range_le {f : K.Map ι μ} {g : K.Map κ μ} (h : f.range ≤ g.range) : ∃ c : K.Map ι κ, g.comp c = f := by
  obtain ⟨q, m, e, -⟩ := exists_proj_act (ball 0) g.ker
  choose c _ k using fun x => Lin.Map.mem_image.1 (h (Lin.Map.mem_image.2 ⟨x, mem_top, rfl⟩))
  refine ⟨⟨fun x => c x - q (c x), (1 - q).graph.relComp (g.graph.relSymm.relComp f.graph), fun x y => ?_⟩, Lin.Map.ext fun x => ?_⟩
  · suffices (∃ u, g u = f x ∧ u - q u = y) ↔ c x - q (c x) = y by simpa [eq_comm (a := f x)] using this
    refine ⟨?_, fun h => ⟨_, k x, h⟩⟩
    rintro ⟨u, a, rfl⟩
    rw [sub_eq_sub_iff_sub_eq_sub, ← map_sub, e _ (by simp [k, a])]
  · change g (c x - q (c x)) = _
    simpa [k] using m (c x)

variable (K) in
def denominators : Filter (Bop K) where
  sets := {s | ∀ ε > 0, ∃ X : K.Sub Unit, 1 - ε < rk X ∧ ∀ a, (Bop.val a).range ≤ X → a ∈ s}
  univ_sets ε p := ⟨⊤, by simpa⟩
  sets_of_superset h l ε p := (h ε p).imp fun _ k => ⟨k.1, fun a m => l (k.2 a m)⟩
  inter_sets h k ε p := by
    obtain ⟨⟨X, x, a⟩, Y, y, b⟩ := And.intro (h _ (half_pos p)) (k _ (half_pos p))
    exact ⟨X ⊓ Y, by linarith [rk_sup_add_inf X Y, rk_le_one (X ⊔ Y)], fun c l => ⟨a c (le_inf_iff.1 l).1, b c (le_inf_iff.1 l).2⟩⟩

namespace denominators

theorem eventually_iff : (∀ᶠ a in denominators K, p a) ↔ ∀ ε > 0, ∃ X : K.Sub Unit, 1 - ε < rk X ∧ ∀ a, (Bop.val a).range ≤ X → p a := .rfl

theorem exists_proj (h : ∀ᶠ a in denominators K, p a) {r : ℝ} (l : r < 1) : ∃ e : Bop K, e * e = e ∧ Divisible 0 (Bop.val e) ∧ r < e.rank ∧ p e := by
  obtain ⟨X, x, h⟩ := h (1 - r) (sub_pos.2 l)
  obtain ⟨e, rfl, a, b⟩ := exists_projection X
  exact ⟨e, b e le_rfl, a.le.trans inf_le_right, by simpa [Bop.rank] using x, h e le_rfl⟩

theorem mul_left (h : ∀ᶠ a in denominators K, p a) (b : Bop K) : ∀ᶠ a in denominators K, p (b * a) := fun ε e => by
  obtain ⟨X, x, h⟩ := h ε e
  refine ⟨(Bop.val b).preimage X, x.trans_le ?_, fun a l => h _ ?_⟩
  · have := (Bop.val b).excess_preimage_le₄ ⊤ X
    rw [Lin.Map.preimage_top, excess_of_ge₂ le_top, excess_of_ge₂ le_top] at this; linarith
  · rwa [map_mul, Lin.Map.mul_eq_comp, Lin.Map.range, Lin.Map.image_comp, Lin.Map.image_le_iff]

theorem of_near (h : ∀ ε > 0, ∃ X : K.Sub Unit, 1 - ε < rk X ∧ ∀ a, (Bop.val a).range ≤ X → ∀ᶠ b in denominators K, p (a * b)) :
    ∀ᶠ a in denominators K, p a := fun ε p => by
  obtain ⟨X, x, h⟩ := h _ (half_pos p)
  obtain ⟨e, r, -, f⟩ := exists_projection X
  obtain ⟨Y, y, k⟩ := h e r.le _ (half_pos p)
  exact ⟨X ⊓ Y, by linarith [rk_sup_add_inf X Y, rk_le_one (X ⊔ Y)], fun a l => f a (le_inf_iff.1 l).1 ▸ k a (le_inf_iff.1 l).2⟩

theorem join (h : ∀ᶠ a in denominators K, ∀ᶠ b in denominators K, p (a * b)) : ∀ᶠ a in denominators K, p a := of_near h

theorem bounded (f : K.Map Unit Unit) : ∀ᶠ a in denominators K, ∃ b, Bop.val b = f * Bop.val a := fun ε p => by
  obtain ⟨t, h⟩ := ((tendsto_lead_atTop (f.submodulePreimage (ball 0))).eventually_const_lt (u := 1 - ε) (by simpa)).exists
  obtain ⟨X, l, e⟩ := exists_lat_le (twist (-t) (f.submodulePreimage (ball 0)))
  obtain ⟨q, -, k, m⟩ := exists_projection X
  refine ⟨X, by simpa [lead, ← e] using h, fun a r => ⟨.mk (f * Bop.val q) ⟨-t, ?_⟩ * a, by rw [map_mul, Bop.val_mk, mul_assoc, ← map_mul, m a r]⟩⟩
  rw [Divisible, act_mul, act_le_iff]
  exact k.le.trans (l.trans (by rw [← preact_twist]; simp))

theorem of_rank (h : ∀ r < 1, ∃ e : Bop K, r < e.rank ∧ ∀ a, p (e * a)) : ∀ᶠ a in denominators K, p a := of_near fun ε q => by
  obtain ⟨e, r, h⟩ := h (1 - ε) (by simpa)
  refine ⟨_, r, fun a l => ?_⟩
  obtain ⟨c, k⟩ := exists_comp_of_range_le l
  filter_upwards [bounded c] with b ⟨d, m⟩
  convert h d using 1
  exact Bop.ext (by rw [map_mul, map_mul, m, ← k]; rfl)

theorem range_le {f : K.Map Unit ι} {Y} (h : ∀ᶠ a in denominators K, (f.comp (Bop.val a)).range ≤ Y) : f.range ≤ Y := by
  rw [Lin.Map.image_le_iff]
  refine (eq_of_le_of_rk_le le_top (le_of_forall_lt fun r l => ?_)).ge
  obtain ⟨e, -, -, k, m⟩ := exists_proj h (r := r) (by simpa using l)
  rw [Lin.Map.range, Lin.Map.image_comp, Lin.Map.image_le_iff] at m
  exact k.trans_le (rk_mono m)

end denominators

@[simp] theorem column_apply (v : ι → Bop K) (x) : column v x = fun i => Bop.val (v i) x () := by simp [column]

theorem column_injective : Function.Injective (column (K := K) (ι := ι)) := fun v w e =>
  funext fun i => Bop.ext (Lin.Map.ext fun x => funext fun _ => by simpa using congr($e x i))

@[simp] theorem column_zero : column (0 : ι → Bop K) = 0 := by ext; simp

@[simp] theorem column_add (v w : ι → Bop K) : column (v + w) = column v + column w := by ext; simp

@[simp] theorem column_smul (a : (Bop K)ᵐᵒᵖ) (v : ι → Bop K) : column (a • v) = (column v).comp (Bop.val a.unop) := by
  ext; simp [MulOpposite.smul_eq_mul_unop]

@[simp] theorem column_unit (v : Unit → Bop K) : column v = Bop.val (v ()) := by ext; simp

theorem denominators.column (f : K.Map Unit ι) : ∀ᶠ a in denominators K, ∃ v, column v = f.comp (Bop.val a) := by
  filter_upwards [eventually_all.2 fun i : ι => bounded ((Lin.Map.ofMat (.pull fun _ => i)).comp f)] with a h
  choose v e using h
  exact ⟨v, by ext; simp [e]⟩

theorem le_of_columns {X Y : K.Sub ι} (h : ∀ v, (column v).range ≤ X → (column v).range ≤ Y) : X ≤ Y := by
  classical
  have := Fintype.ofFinite ι
  have k (f : K.Map Unit ι) (l : ∀ x, f x ∈ X) (x) : f x ∈ Y := by
    refine denominators.range_le (f := f) ?_ (Lin.Map.mem_image.2 ⟨x, mem_top, rfl⟩)
    filter_upwards [denominators.column f] with a ⟨v, e⟩
    exact e ▸ h v (Lin.Map.image_le_iff.2 fun x _ => by simp [e, l])
  obtain ⟨e, m, f, -⟩ := exists_proj_act (ball 0) X
  intro x l
  have : x = ∑ i, column (Pi.single i (1 : Bop K)) fun _ => x i := by
    ext j; rw [Finset.sum_apply, Finset.sum_eq_single j] <;> simp +contextual [Ne.symm]
  rw [← f x l, this, map_sum]
  exact sum_mem fun i _ => k (e.comp _) (fun _ => m _) _

end SteinbergRankThree.Lam
