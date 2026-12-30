import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.Atlas
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.PencilDetection
noncomputable section
namespace FormsAsCovers.Summit.Counted
open Grand Grand.Limit FormsAsCovers.Graph Filter Topology Finset
variable {P E : Type} {d e : ℕ} [Meets d P] [AddCommGroup E]

def IsLimit (val : P → Val E) (v : P → ℝ) : Prop := ∀ ε > 0, ∃ Δ, IsPolytope Δ ∧ ∀ p, |v p - Δ (val p)| ≤ ε * weak p

structure Base (W : Counted P) (e : ℕ) where
  source : Source (e + 1)
  hom : source.Hom W.toSource
  real (c : ℝ) (ψ) : ∃ χ, ∀ p, W.val p (hom.exp χ) = c * W.val p (hom.exp ψ)
  m : ℕ
  dim : e + m = d
  fibre : Val W.E → ℝ
  polytope : IsPolytope fibre
  degree : ℝ
  pos : 0 < degree
  numbers (z) : W.numbers.num (Chow.map hom.exp z * .of fibre ^ m) = degree * source.numbers.num z
  size : P → ℝ
  convex : IsConvex size
  nonneg : 0 ≤ size
  le : size ≤ majorant
  limit : IsLimit (fun p => (W.val p).comp hom.exp) size
  bound (ψ) : ∃ M, ∀ p, |W.val p (hom.exp ψ)| ≤ M * size p

namespace Base
variable {W : Counted P} (B : W.Base e) {v w : P → ℝ}

structure Place where
  val : P
  pos : 0 < B.size val

abbrev val (p : P) : Val B.source.E := (W.val p).comp B.hom.exp

def pull : (B.Place → ℝ) →ₗ[ℝ] P → ℝ where
  toFun u p := if h : 0 < B.size p then u ⟨p, h⟩ else 0
  map_add' _ _ := funext fun p => by by_cases h : 0 < B.size p <;> simp [h] <;> rfl
  map_smul' _ _ := funext fun p => by by_cases h : 0 < B.size p <;> simp [h] <;> rfl

variable {B} {u : B.Place → ℝ}

@[simp] theorem pull_val (p : B.Place) : B.pull u p.1 = u p := dite_eq_left p.2

theorem pull_zero {p} (h : B.size p = 0) : B.pull u p = 0 := dite_eq_right h.not_gt

@[elab_as_elim] theorem cases {Q : P → Prop} (B : W.Base e) (p) (pos : ∀ q : B.Place, Q q.1) (zero : ∀ q, B.size q = 0 → Q q) : Q p :=
  (B.nonneg p).lt_or_eq.elim (fun h => pos ⟨p, h⟩) fun h => zero p h.symm

theorem val_zero {p} (h : B.size p = 0) : B.val p = 0 := AddMonoidHom.ext fun ψ => (B.bound ψ).elim fun _ l => by simpa [h] using l p

theorem pull_eq (h : ∀ p, B.size p = 0 → v p = 0) : B.pull (v ·.1) = v := funext fun p => B.cases p (pull_val ·) fun p z => (pull_zero z).trans (h p z).symm

theorem pull_toric {D} (t : IsToric D) : B.pull (D <| B.val ·.1) = fun p => D (B.val p) :=
  pull_eq (v := fun p => D (B.val p)) fun p z => by simpa [val_zero z] using t.map_smul le_rfl 0

theorem pull_sup (u v : B.Place → ℝ) : B.pull (u ⊔ v) = B.pull u ⊔ B.pull v := funext fun p => B.cases p (by simp) fun _ z => by simp [pull_zero z]

theorem pull_nonneg (h : 0 ≤ u) : 0 ≤ B.pull u := fun p => B.cases p (by simpa using h ·) fun _ z => (pull_zero z).ge

variable (B) in
structure Descends (v : P → ℝ) : Prop where
  convex : IsConvex v
  limit : IsLimit B.val v
  bound : ∃ M, ∀ p, |v p| ≤ M * B.size p

theorem Descends.pull_eq (h : B.Descends v) : B.pull (v ·.1) = v := Base.pull_eq fun p z => h.bound.elim fun _ l => by simpa [z] using l p

theorem descends_unit (ψ) : B.Descends (B.val · ψ) := ⟨Divisors.unit_mem ((W.mem_units _).2 ⟨_, rfl⟩),
  fun ε z => ⟨(· ψ), by fun_prop, fun p => by simpa using (mul_pos z (weak_pos p)).le⟩, B.bound ψ⟩

theorem descends_size : B.Descends B.size := ⟨B.convex, B.limit, 1, fun p => by simp [abs_of_nonneg (B.nonneg p)]⟩

theorem Descends.combine {f : ℝ → ℝ → ℝ} (a : B.Descends v) (b : B.Descends w) (zero : f 0 0 = 0) (lip : ∀ x y x' y', |f x y - f x' y'| ≤ |x - x'| + |y - y'|)
    (poly : ∀ {Δ Γ : Val B.source.E → ℝ}, IsPolytope Δ → IsPolytope Γ → IsPolytope fun G => f (Δ G) (Γ G)) (c : IsConvex fun p => f (v p) (w p)) :
    B.Descends fun p => f (v p) (w p) :=
  ⟨c, fun ε z => let ⟨_, x, l⟩ := a.limit _ (half_pos z); let ⟨_, y, k⟩ := b.limit _ (half_pos z); ⟨_, poly x y, fun p => by grw [lip, l, k]; linarith⟩,
    let ⟨M, l⟩ := a.bound; let ⟨N, k⟩ := b.bound; ⟨M + N, fun p => by have := lip (v p) (w p) 0 0; simp only [zero, sub_zero] at this; linarith [l p, k p]⟩⟩

theorem Descends.smul (a : B.Descends v) {c : ℝ} (z : 0 ≤ c) : B.Descends (c • v) := by
  refine ⟨Divisors.smul_mem z a.convex, fun ε p => ?_, a.bound.elim fun M l => ⟨c * M, fun p => by dsimp; grw [abs_mul, l, abs_of_nonneg z, mul_assoc]⟩⟩
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt p c
  obtain ⟨_, ⟨s, ne, rfl⟩, l⟩ := a.limit δ q
  choose χ h using B.real c
  refine ⟨fun G => s.sup' ne (G <| χ ·), .fun_finsetSup' _ fun _ _ => by fun_prop, fun x => ?_⟩
  have e : (s.sup' ne fun ψ => B.val x (χ ψ)) = c * s.sup' ne (B.val x ·) :=
    (sup'_congr ne rfl fun ψ _ => h ψ x).trans (apply_sup'_eq_sup'_comp ne (c * ·) fun _ _ => mul_max_of_nonneg _ _ z).symm
  have := weak_pos x
  beta_reduce at l ⊢
  grw [e, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg z, l, ← mul_assoc, small]

variable (B)

def cut : Graph.Cycle P := cl (B.fibre <| W.val ·) ^ B.m

theorem isPoly_fibre : IsPoly (B.fibre <| W.val ·) := (Square.isPoly_iff W.mem_units).2 ⟨_, B.polytope, rfl⟩

theorem deg_toric {j} {D : Fin j → Val B.source.E → ℝ} (t : ∀ i, IsToric (D i)) :
    deg ((∏ i, cl fun p => D i (B.val p)) * B.cut) = B.degree * B.source.numbers.num (∏ i, .of (D i)) := by
  obtain ⟨κ, of, eq⟩ := Square.exists_chow W.mem_units W.computes
  rw [← B.numbers, ← eq, map_mul κ, map_pow, of B.polytope.toric, map_prod, map_prod]
  simp only [Chow.map_of _ (t _), of ((t _).comp _), cut]

theorem exists_place : Nonempty B.Place := by
  by_contra! no
  have q := IsPolytope.sum (s := univ) fun j _ => Powers.isPolytope_lift (𝓕 := B.source.𝓕) (B.source.R j).polytope
  have := B.deg_toric (j := e + 1) fun _ => q.toric
  rw [← pull_toric q.toric, Subsingleton.elim (α := B.Place → ℝ) (fun _ => _) 0] at this
  have v := B.source.𝓚.vol_ruler B.source.𝓢 B.source.dim
  simp only [map_zero, Fin.prod_const, zero_pow e.succ_ne_zero, zero_mul, zero_eq_mul, B.pos.ne', false_or] at this
  exact zero_ne_one ((zero_div _).symm.trans ((congrArg (· / _) this.symm).trans v))

instance divisors : Divisors B.Place where
  majorant p := B.size p.1
  units := ⟨⟨⟨{u | ∃ ψ, (B.val ·.1 ψ) = u}, by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, funext fun _ => map_add ..⟩⟩, 0, funext fun _ => map_zero _⟩, by
    rintro c _ ⟨ψ, rfl⟩; exact (B.real c ψ).imp fun _ h => funext (h ·.1)⟩
  cone := {u | B.Descends (B.pull u)}
  nonempty := B.exists_place
  majorant_pos p := p.2
  majorant_mem := (congrArg B.Descends descends_size.pull_eq).mpr descends_size
  unit_mem := by rintro _ ⟨ψ, rfl⟩; exact (congrArg B.Descends (descends_unit ψ).pull_eq).mpr (descends_unit ψ)
  exists_le h := h.bound.imp fun _ l p => by simpa using l p.1
  add_mem {u v} a b := (congrArg B.Descends (map_add B.pull u v)).mpr <| a.combine (f := (· + ·)) b (add_zero _) (by grind) .add (Divisors.add_mem a.1 b.1)
  smul_mem {u c} z a := (congrArg B.Descends (map_smul B.pull c u)).mpr (a.smul z)
  sup_mem {u v} a b := (congrArg B.Descends (pull_sup u v)).mpr <| a.combine (f := max) b (max_self _) (by grind) .sup (Divisors.sup_mem a.1 b.1)
  limit_mem {u} h := by
    replace h : ∀ ε > 0, ∃ v, B.Descends v ∧ ∀ p, |B.pull u p - v p| ≤ ε * B.size p := fun ε z => let ⟨v, m, l⟩ := h ε z
      ⟨_, m, fun p => B.cases p (by simpa using l ·) fun _ z => by simp [pull_zero z, z]⟩
    refine ⟨Divisors.limit_mem fun ε z => (h ε z).imp fun v k => ⟨k.1.1, fun p => by grw [k.2, B.le p]⟩, fun ε z => ?_, ?_⟩
    · obtain ⟨v, k, l⟩ := h _ (half_pos z)
      exact (k.limit _ (half_pos z)).imp fun Δ q => ⟨q.1, fun p => by grw [abs_sub_le _ (v p), l, q.2, B.le p, le_weak]; linarith⟩
    · obtain ⟨v, ⟨-, -, M, k⟩, l⟩ := h 1 one_pos
      exact ⟨1 + M, fun p => by linarith [l p, k p, abs_sub_abs_le_abs_sub (B.pull u p) (v p)]⟩

variable {B}

theorem isConvex_iff : IsConvex u ↔ B.Descends (B.pull u) := .rfl

theorem Descends.isConvex (h : B.Descends v) : IsConvex fun p : B.Place => v p.1 := isConvex_iff.2 (h.pull_eq.symm ▸ h)

theorem isDivisor_pull : IsDivisor u → IsDivisor (B.pull u)
  | ⟨H, a, b⟩ => ⟨B.pull H, (congrArg IsConvex (map_add B.pull H u)).mp a.1, (congrArg IsConvex (map_sub B.pull H u)).mp b.1⟩

theorem isPoly_pull (h : IsPoly u) : IsPoly (B.pull u) := by
  obtain ⟨Δ, q, rfl⟩ := (Square.isPoly_iff (val := fun p : B.Place => B.val p.1) fun _ => .rfl).1 h
  exact (Square.isPoly_iff W.mem_units).2 ⟨_, q.comp _, (pull_toric q.toric).symm⟩

variable (B)

theorem isPull : IsPull B.pull := ⟨fun p => B.cases p (fun q => .inl ⟨q, fun _ => pull_val q⟩) fun _ z => .inr fun _ => pull_zero z, fun h => h.1⟩

abbrev cycles : Subalgebra ℝ (Graph.Cycle P) := Algebra.adjoin ℝ ((cl <| B.pull ·) '' {u | IsConvex u})

theorem exists_class : ∃ f : (B.Place → ℝ) →ₗ[ℝ] B.cycles, (∀ {u}, IsDivisor u → f u = cl (B.pull u)) ∧ ∀ u, ∃ v, (f u).1 = cl v := by
  obtain ⟨f, h⟩ := (LinearMap.id (R := ℝ) (M := B.cycles.toSubmodule.comap (cl ∘ₗ B.pull))).exists_extend
  refine ⟨((cl ∘ₗ B.pull).restrict (q := B.cycles.toSubmodule) fun _ => id) ∘ₗ f, fun {u} ⟨H, k⟩ => congr(cl (B.pull ($h ⟨u, ?_⟩).1)), fun _ => ⟨_, rfl⟩⟩
  simpa using B.cycles.sub_mem (Algebra.subset_adjoin ⟨H + u, k.1, rfl⟩) (Algebra.subset_adjoin ⟨H, k.convex, rfl⟩)

theorem exists_append {Q : (P → ℝ) → Prop} {H : Fin e → P → ℝ} (h : ∀ i, Q (H i)) (q : Q (B.fibre <| W.val ·)) :
    ∃ K : Fin d → P → ℝ, (∀ i, Q (K i)) ∧ (∏ i, cl (H i)) * B.cut = ∏ i, cl (K i) :=
  ⟨Fin.append H (fun _ : Fin B.m => (B.fibre <| W.val ·)) ∘ (finCongr B.dim).symm, fun i => by
    rw [Function.comp]; induction (finCongr B.dim).symm i using Fin.addCases <;> simp [*],
    .trans (by simp [Fin.prod_univ_add, cut]) ((finCongr B.dim).symm.prod_comp fun i => cl (Fin.append H (fun _ => (B.fibre <| W.val ·)) i)).symm⟩

instance meets : Meets e B.Place :=
  have eq {u} := B.exists_class.choose_spec.1 (u := u)
  have val {D} {H : Fin e → _} (a : IsDivisor D) (b : ∀ i, IsConvex (H i)) : ↑(B.exists_class.choose D * ∏ i, B.exists_class.choose (H i)) * B.cut =
      cl (B.pull D) * ((∏ i, cl (B.pull (H i))) * B.cut) := by simp [eq a, eq (b _).isDivisor, mul_assoc]
  have le {u} (h : ∀ p : B.Place, |u p| ≤ weak p.1) (p) : |B.pull u p| ≤ weak p := B.cases p (by simpa using h ·) fun p z => by simpa [pull_zero z] using (weak_pos p).le
  { Cycle := B.cycles
    cl := B.exists_class.choose
    span := top_unique <| (Algebra.adjoin_adjoin_coe_preimage ..).ge.trans <| Algebra.adjoin_mono fun _ ⟨u, c, h⟩ => ⟨u, c, Subtype.ext ((eq c.out.isDivisor).trans h)⟩
    cl_unit {u} h := Subtype.ext <| (eq (.of_unit h)).trans <| cl_unit <| by obtain ⟨ψ, rfl⟩ := h; exact (W.mem_units _).2 ⟨_, (descends_unit ψ).pull_eq.symm⟩
    apart a b c := Subtype.ext <| by
      simpa [eq (a _)] using Meets.apart (isDivisor_pull <| a ·) (pull_nonneg <| b ·) fun p =>
        B.cases p (by simpa using c ·) fun _ z => (c B.exists_place.some).imp fun _ _ => pull_zero z
    deg := B.degree⁻¹ • deg ∘ₗ .mulRight ℝ B.cut ∘ₗ B.cycles.val.toLinearMap
    graded {k} u ne := by
      choose v h using B.exists_class.choose_spec.2
      simpa [h, B.pos.ne', cut, Fin.prod_univ_add] using Meets.graded (Fin.append (v <| u ·) fun _ : Fin B.m => (B.fibre <| W.val ·)) (by have := B.dim; omega)
    nonneg a b c := mul_nonneg (inv_pos.2 B.pos).le <| le_of_le_of_eq
      (((Made.prod (c · |>.1)).mul (.pow B.isPoly_fibre.convex _)).nonneg (isDivisor_pull a) (pull_nonneg b)) (congrArg deg (val a c).symm)
    weak p := weak p.1
    le_weak p := (B.le p.1).trans (le_weak _)
    dense c ε z := let ⟨Δ, q, l⟩ := c.2 ε z
      ⟨_, (Square.isPoly_iff (val := fun p : B.Place => B.val p.1) fun _ => .rfl).2 ⟨Δ, q, rfl⟩, fun p => by simpa using l p.1⟩
    bound := by
      obtain ⟨⟨C, h⟩, M, z, l⟩ := And.intro (Tests.exists_weak_bound P) B.isPoly_fibre.convex.isDivisor.le_weak
      refine ⟨B.degree⁻¹ * ((M + 1) ^ d * C * 1), fun D H a b x y => mul_le_mul_of_nonneg_left ((congrArg deg (val a b)).trans_le ?_) (inv_pos.2 B.pos).le⟩
      obtain ⟨K, k, e⟩ := B.exists_append (Q := fun u => IsConvex u ∧ ∀ p, |u p| ≤ (M + 1) * weak p)
        (fun i => ⟨(b i).1, fun p => by nlinarith [le (y i) p, weak_pos p]⟩) ⟨B.isPoly_fibre.convex, fun p => by linarith [l p, weak_pos p]⟩
      exact e ▸ le_of_abs_le (h 1 one_pos _ (by linarith) _ K (isDivisor_pull a) (k · |>.1) (by simpa using le x) (k · |>.2))
    small {D H} a b c q := by
      obtain ⟨K, k, e⟩ := B.exists_append (isPoly_pull <| q ·) B.isPoly_fibre
      have := (Meets.small (isDivisor_pull <| a ·) (fun _ _ l => by simpa using pull_nonneg (sub_nonneg.2 (b l)))
        (fun p => B.cases p (by simpa using c ·) fun _ z => by simp [pull_zero z]) k).const_mul B.degree⁻¹
      rw [mul_zero, ← e] at this
      exact this.congr fun n => congrArg (_ * deg ·) (val (a n) (q · |>.convex)).symm }

abbrev counted : Counted B.Place where
  toSource := B.source
  val p := B.val p.1
  mem_units _ := .rfl
  computes j D t := by
    have c {Δ} (q : IsPolytope Δ) := ((Square.isPoly_iff (val := fun p : B.Place => B.val p.1) fun _ => .rfl).2 ⟨Δ, q, rfl⟩).convex.isDivisor
    have a (i) : IsDivisor fun p : B.Place => D i (B.val p.1) := let ⟨_, _, p, q, e⟩ := t i; e ▸ (c p).sub (c q)
    change B.degree⁻¹ * deg ((∏ i, B.exists_class.choose fun p => D i (B.val p.1)).1 * B.cut) = _
    simp only [SubmonoidClass.coe_finsetProd, B.exists_class.choose_spec.1 (a _), pull_toric (t _), B.deg_toric t, inv_mul_cancel_left₀ B.pos.ne']
  separable := by
    obtain ⟨s, count, h⟩ := W.separable
    have := count.to_subtype
    have (x : s × ℚ) : ∃ ψ, (∃ ψ, ∀ p, |W.val p x.1 - B.val p ψ| ≤ x.2 * weak p) → ∀ p, |W.val p x.1 - B.val p ψ| ≤ x.2 * weak p :=
      (em _).elim (Exists.imp fun _ h _ => h) fun h => ⟨0, (absurd · h)⟩
    choose f k using this
    refine ⟨_, Set.countable_range f, fun ψ ε z => ?_⟩
    obtain ⟨r, q, l⟩ := exists_rat_btwn (half_pos z)
    obtain ⟨χ, m, a⟩ := h (B.hom.exp ψ) r q
    refine ⟨_, ⟨(⟨χ, m⟩, r), rfl⟩, fun p => (abs_sub_le _ (W.val p.1 χ) _).trans ?_⟩
    have := weak_pos p.1
    grw [abs_sub_comm, k (⟨χ, m⟩, r) ⟨ψ, a⟩ p.1, show |W.val p.1 χ - B.val p.1 ψ| ≤ _ from a p.1, l]
    exact le_of_eq (by change _ = ε * weak p.1; ring)

theorem eventually_hom (A : B.counted.Atlas) : ∀ᶠ A' in W.aligned, ∃ f : A.model.Hom A'.model B.pull, f.change = B.hom.change :=
  (A.eventually_maps (W' := W) B.hom).mono fun _ h => ⟨Atlas.hom h B.isPull (fun ψ => (descends_unit ψ).pull_eq.symm)
    ⟨1, one_pos, fun p => B.cases p (fun q => by rw [pull_val, one_mul]; rfl) fun p z => by simpa [pull_zero z] using (weak_pos p).le⟩, rfl⟩

end Base
end FormsAsCovers.Summit.Counted
