import Gln.GaussianModel.Foundations.Laurent.Dirichlet.HarmonicMeasure
import Gln.GaussianModel.Foundations.Laurent.Dirichlet.Fourier

noncomputable section
namespace GaussianFoundations.Laurent.Dirichlet
open Set Function Filter Topology MeasureTheory Label Ser

variable {F F' F'' : Type} [OpField F] [OpField F'] [OpField F''] {φ : F →ₒ F'} {χ : F →ₒ F''} {ψ : Ser F' →ₒ Ser F''}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] {𝒟 : Disc F G} {p q q' : Point φ} {P Q : Point χ}
  {f : G → ℝ} {r d d' : ℝ} {a b : Frame} {Θ : Side → Ser (Ser F)} {ν ν' μ : Measure G}

structure Moves (ψ : Ser F' →ₒ Ser F'') (r : ℝ) (p : Point φ) (P : Point χ) : Prop where
  scales : Scales ψ r
  const (x) : ψ (C (φ x)) = C (χ x)
  val : ψ.scalar p.val = P.val

namespace Point
variable (p : Point φ)

abbrev up : Point (C.comp φ) := ⟨C.scalar p.c, p.n, by simp, p.pos⟩

abbrev generic : Point (C.comp φ) := ⟨t F' * C.scalar p.c, p.n, by simp, p.pos⟩

abbrev root {k : ℕ} (l : 0 < k) : Point φ := ⟨p.c, k * p.n, p.c_ne, mul_pos l p.pos⟩

theorem moves_up : Moves (Ser.map C) 1 p p.up := ⟨scales_map _, by simp, by simp [val]⟩
theorem moves_root {k : ℕ} (l : 0 < k) : Moves (expand k) k p (p.root l) := ⟨scales_expand l.ne', by simp, by simp [val, l.ne', pow_mul]⟩

end Point

namespace Moves
variable (h : Moves ψ r p P)
include h

theorem depth : P.n = r * p.n := by simpa [h.val] using h.scales.ord p.val

theorem fibre : (𝒟.fibre p).image ψ = 𝒟.fibre P :=
  have := h.scales.adic; (Cover.image_image ..).trans (congrArg _ (hom_ext (by simp [h.const]) (by simp [h.val])))

theorem c [𝒟.HasEquivalentFibres] (k : Moves ψ r q Q) : 𝒟.c P Q = (𝒟.c p q).image ψ := Disc.c_eq (by simpa only [h.fibre, k.fibre] using (𝒟.isIso p q).image ψ)

theorem harmonic [𝒟.HasEquivalentFibres] (k : Moves ψ r q Q) (n : 𝒟.Harmonic p q ν) : 𝒟.Harmonic P Q ν := by
  refine ⟨n.1, Nat.cast_lt (α := ℝ).1 ?_, fun o s => ?_⟩
  · simp [h.depth, k.depth, h.scales.pos, n.lt]
  rw [h.c k, ev, ← h.val, ← k.val, ← map_div₀, ← h.scales.eval h.const (o.plane s), h.depth, k.depth]
  exact ((n.above o s).image h.scales).mono fun _ => by linarith

end Moves

variable (p q) in
structure Takes (X : Ser (Ser F')) (Z : Ser F') (d : ℝ) : Prop where
  pole : ∃ r, X ∈ Val₂ (-d) r
  value : Ser.eval (.id F') (p.val / q.val) (t F') X = Z

def Point.circle (q : Point φ) : Point (Ser.map φ) := ⟨C.scalar q.c, q.n, by simp, q.pos⟩

theorem circle_mulVar : q.circle.emb.comp mulVar = q.generic.emb := hom_ext (by simp) <| by
  have : q.circle.emb.scalar (C.scalar (t F)) = C.scalar (t F') := by simp [Point.emb]
  simp only [comp_scalar_apply, mulVar_t, map_mul, this, Point.emb_t]; simp [Point.val, Point.circle, mul_assoc]

theorem Disc.c_generic : 𝒟.c q.generic q.up = 𝒟.edge.image q.circle.emb := c_eq <| by
  have : q.circle.emb.comp (Ser.map C) = q.up.emb := hom_ext (by simp) (by simp; rfl)
  simpa only [Cover.image_image, circle_mulVar, this, fibre] using 𝒟.isIso_edge.image q.circle.emb

section
variable (l : q.n < p.n) {X : Ser (Ser F)}
include l

theorem Takes.mul {X X' Z Z'} : Takes p q X Z d → Takes p q X' Z' d' → Takes p q (X * X') (Z * Z') (d + d') := fun ⟨⟨_, h⟩, e⟩ ⟨⟨_, k⟩, f⟩ =>
  ⟨⟨_, neg_add d d' ▸ Val₂.mul h k⟩, by rw [eval_mul (by simpa) (by simp) (by in_plane) (by in_plane), e, f]⟩

theorem Takes.val {X Z} (h : Takes p q X Z d) (v : X ∈ Val r) : Z ∈ Val ((p.n - q.n) * -d + r) := h.pole.elim fun _ k => by
  simpa [h.value] using Val₂.eval (φ := .id F') (s := p.val / q.val) (u := t F') (mem_val₂.2 ⟨v, (mem_val₂.1 k).2⟩) (by simpa) (by simp)

theorem takes_circle (h : X ∈ Val₂ (-d) r) : Takes p q (q.circle.emb X) (ev p q X) d := by
  have k := (map_mem_val₂_iff (φ := φ)).2 h
  have e : q.circle.emb X = subst (C.scalar (C.scalar q.c) * t _ ^ (q.n : ℤ)) (Ser.map (Ser.map φ) X) := by rw [zpow_natCast]; rfl
  refine ⟨⟨_, e ▸ Val₂.mono (Val₂.subst_monomial k (by simp) (by simp) (by simp)) (by simp) le_rfl⟩, ?_⟩
  rw [e, eval_subst (by in_plane), Ser.eval_map (by in_plane)] <;> first | simpa | simp [ev, Point.val]

theorem takes_generic (k : q'.n < q.n) (h : X ∈ Val₂ 0 r) : Takes p q (ev q.generic q'.up X) (ev p q' X) 0 := by
  have e : ev q.generic q'.up = Ser.eval (C.comp φ) (C.scalar (t F' * C.scalar (q.c / q'.c)) * t _ ^ (q.n - q'.n : ℤ))
      (C.scalar (C.scalar q'.c) * t _ ^ (q'.n : ℤ)) := by
    rw [ev]; congr 1 <;> simp [Point.val, zpow_sub₀]; ring
  have o : 0 ≤ ord (t F' * C.scalar (q.c / q'.c)) := by rw [ord_mul, ord_C] <;> simp
  refine ⟨⟨_, e ▸ Val₂.mono (Val₂.eval_monomials h (by simp) (by simp) o (by simp) (by simpa) (by simp)) (by simp) le_rfl⟩, ?_⟩
  rw [e, eval_eval (by in_plane) (by simp) (by simp) o (by simp) (by simpa) (by simp) (by simpa) (by simp), ev]
  congr 2; simp [l, zpow_sub₀]; simp only [Point.val]; field_simp (disch := simp)

end

namespace Disc.Harmonic
variable (h : 𝒟.Harmonic p q ν)
include h

theorem near (o : 𝒟.IsOuter f a b Θ) (s : Side) :
    ∀ᶠ B in balls 1, s.mul (𝒟.c p q a b B) (ev p q (Θ s)) ∈ Val (s.sign * (q.n * ∫ x, f x ∂ν) - 1 - 600 * 𝒟.D * p.n) :=
  ((h.above o s).near (((h.continuous o.continuous).const_mul _).const_mul _) (by simp)).filter_mono inf_le_left

variable [𝒟.HasEquivalentFibres]

theorem unique (k : 𝒟.Harmonic p q ν') : ν = ν' := by
  have := h.1.1; have := k.1.1
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  suffices ∀ {ν ν'}, 𝒟.Harmonic p q ν → 𝒟.Harmonic p q ν' → q.n * ∫ x, f x ∂ν ≤ q.n * ∫ x, f x ∂ν' by simpa using (this h k).antisymm (this k h)
  refine fun {ν ν'} h k => le_of_multiples (2 + 1200 * 𝒟.D * p.n) fun n => ?_
  obtain ⟨a, b, ab⟩ := Frame.exists_two
  obtain ⟨Θ, o, -⟩ := 𝒟.exists_outer (f := (n * f ·)) (z := b) (by fun_prop) a.fst_apart_snd (by apart)
  obtain ⟨B, ⟨-, u⟩, v, w⟩ := ((in_balls isOpen_univ trivial).and ((h.near o .left).and (k.near o .right))).exists
  simp only [o.mem_iff h.lt u, integral_const_mul, Side.sign] at v w
  linarith [o.height_le h.lt u]

theorem compose (k : 𝒟.Harmonic p q' ν') (m : 𝒟.Harmonic q'.generic q.up μ) (c : Continuous f) : ∫ x, f x ∂ν = ∫ g, ∫ x, f (x * g) ∂μ ∂ν' := by
  suffices ∃ K, ∀ f : G → ℝ, Continuous f → q.n * ∫ g, ∫ x, f (x * g) ∂μ ∂ν' ≤ q.n * ∫ x, f x ∂ν + K by
    obtain ⟨K, e⟩ := this
    replace e (r : ℝ) := e _ (c.const_mul r)
    simp only [integral_const_mul] at e
    exact mul_left_cancel₀ (a := (q.n : ℝ)) (by simp) (le_antisymm (le_of_multiples K fun n => by linarith [e (-n)]) (le_of_multiples K fun n => by linarith [e n]))
  refine ⟨2000 * (p.n * 𝒟.D), fun f c => not_lt.1 fun big => ?_⟩
  have l := k.lt
  have mean := m.continuous c
  obtain ⟨a, b, ab⟩ := Frame.exists_two
  obtain ⟨Θ, o, -⟩ := 𝒟.exists_outer (z := b) (mean.const_mul (q.n / q'.n)) a.fst_apart_snd (by apart)
  obtain ⟨Ψ, o', -⟩ := 𝒟.exists_outer (z := a) c b.fst_apart_snd (by apart)
  obtain ⟨A, A', U, U', oa, oa', ou, ou', one, i, j, w, abs⟩ := exists_sets (x := 1) (y := 1)
    (w := fun u v => q.n * ∫ x, f (x * u) ∂μ - q.n * ∫ x, f (x * v) ∂μ) ((mean.fst'.const_mul _).sub (mean.snd'.const_mul _)) (by simp) 1
  have square {F' : Type} [OpField F'] {φ : F →ₒ F'} (p q q' : Point φ) :=
    square_of_comp (𝒟.isIso p q).left (𝒟.comp p q q') (𝒟.comp p q q') a.fst_apart_snd b.fst_apart_snd (by apart)
  have rim := (square q'.generic q.up q'.up).above (A := A) (A' := A') (k := fun g => q.n * ∫ x, f (x * g) ∂μ - 1) (above_one (𝒟.poles_c _ _ _ _))
    (m.above o' .left) continuous_const ((mean.const_mul _).const_mul _) .one (𝒟.poles_c _ _ _ _) (𝒟.poles_fibre _ _ _) (𝒟.poles_c _ _ _ _)
    fun x i y j g => by dsimp; linarith [abs_lt.1 (w x i y j g)]
  have inverse := (o.above .right).image q'.circle.scales
  rw [← Link.image_apply, ← c_generic] at inverse
  have unit := 𝒟.one_le_unit q
  have le : q.n * 𝒟.D ≤ q'.n * 𝒟.D ∧ q'.n * 𝒟.D ≤ p.n * 𝒟.D := by have := 𝒟.poles.nonneg; have : q.n < q'.n := m.lt; constructor <;> gcongr
  have cancel (r : ℝ) : q'.n * (q.n / q'.n * r) = q.n * r := by field_simp (disch := simp)
  replace rim := rim.pairing (r := -620 * (p.n * 𝒟.D)) inverse ((mean.const_mul _).sub continuous_const) fun g => by
    dsimp [Point.circle]; linarith [cancel (∫ x, f (x * g) ∂μ)]
  obtain ⟨_, u⟩ := o.mem .right
  obtain ⟨_, v⟩ := o'.mem .left
  have e := takes_circle l (Val₂.mulVar (𝒟.poles.val a.fst b.fst A))
  rw [← OpHom.comp_apply, circle_mulVar, ev_mulVar l (𝒟.poles.meromorphic.series ..), ← fibre_apply, ← fibre_apply] at e
  have e' : Takes p q' (𝒟.c q.up q'.up b.snd a.snd A') (𝒟.c q q' b.snd a.snd A') 0 := by
    have := (𝒟.poles_c q q').val b.snd a.snd A'
    rw [q.moves_up.c q'.moves_up]; exact ⟨⟨_, by simpa only [neg_zero] using! Val₂.map_C this⟩, by simp [Val.series this]⟩
  have inside := ((takes_circle (d := 0) l (by rwa [neg_zero] : Θ .right ∈ _)).mul l ((e.mul l e').mul l (takes_generic l m.lt v))).val l (by simpa only [Side.left_mul, one_mul] using rim)
  obtain ⟨B, ⟨i, u⟩, x⟩ := ((in_balls ou (by simpa using i)).and (k.near o .left)).exists
  obtain ⟨B', ⟨j, u'⟩, y⟩ := ((in_balls ou' j).and (h.near o' .right)).exists
  have := Val.mul x (Val.mul inside y)
  have s := o.cancel l .left; have s' := o'.cancel h.lt .left
  have ab := (square p q q').absorb oa' fun x m g n y k => abs x m g (j n) y (i k)
  obtain ⟨c₁, c₂, -, -, c₃⟩ := (square p q q').commute (A := A) (A' := A') (B := B) (B' := B')
  simp only [Side.left_mul, Side.right_mul, Side.flip, mul_assoc] at s s' ab this
  rw [s, s', ab, c₁.symm.left_comm, ← mul_assoc (𝒟.fibre p _ _ _)] at this
  refine (𝒟.connected_fibre p).mul_ne_zero (.id _) (by apart) oa ⟨1, one⟩ (𝒟.c_ne_zero p q' o.frames u.1 ⟨1, u.2⟩) (𝒟.c_ne_zero p q o'.frames u'.1 ⟨1, u'.2⟩)
    (Val.idem_eq_zero this (IsIdempotentElem.mul_of_commute (c₂.mul_left c₃) (.mul_of_commute c₁ ((𝒟.fibre p _ _).idem A) (idem ..)) (idem ..)) ?_)
  simp only [integral_const_mul, cancel, Side.sign]; linarith

end Disc.Harmonic
end GaussianFoundations.Laurent.Dirichlet
