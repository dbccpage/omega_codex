import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.LinkedPairs

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory Crossing
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E'] [Complete E']
  [Tensor Fn] [Complete Fn] {𝔰 : Scope C E} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜₀ : Model 𝔰} {𝓜 : 𝓕.Framed} {T : Legs.Tower C.N}
  {X : Base 𝓜₀ 𝓜 T} {𝒱 : Ultrafilter ℕ} {S : Set Position}

theorem Position.exists_form {a φ} (f : IsForm a φ) (h) : ∃ k : C(Position, ℂ), ∀ g, k (.of g) = φ (g.1 * h) := by
  obtain ⟨k, e⟩ := (Function.factorsThrough_iff (f := of) fun g => φ (g.1 * h)).1 fun _ _ e => by obtain ⟨γ, rfl⟩ := of_eq.1 e; simp [mul_assoc, f.left]
  exact ⟨⟨k, isOpenQuotientMap.continuous_comp_iff.1 (e ▸ f.continuous.comp (by fun_prop))⟩, fun g => (congrFun e g).symm⟩

namespace Approach
variable [SteinbergRankThree.Datum] (A : Approach X 𝒱) {k : Position → ℂ} {ψ : (Full D)ˣ → ℂ} (e : ∀ g, k (.of g) = ψ (g.1 * offset A.G.c.𝔭 A.kind))
include e

theorem labels_eq (l) : Types.place A.G.c ⁻¹' peak k l = labels A.G.c.𝔭 ψ A.kind l := by
  ext w; simp only [labels, peak, Set.mem_preimage, Set.mem_ofPred, Types.place, e, Types.lift_eq]
  rw [(Types.unlift A.G.c).symm_apply_eq (y := adele A.G.c.𝔭 w) |>.2 (by simp [Types.unlift, adele, -SplitPrime.sl_apply, Cover.Points.flip_flip])]

theorem sees_form {a b} (f : IsForm a ψ) (t : HasTrace A.G.c.𝔭 b ψ) : A.Sees k := by
  have key {z w} (h : ∀ l, z ∈ labels A.G.c.𝔭 ψ A.kind l → w ∈ labels A.G.c.𝔭 ψ A.kind l) : k (Types.place A.G.c w) = k (Types.place A.G.c z) := by
    simp only [← A.labels_eq e, Set.mem_preimage, peak, Set.mem_ofPred, Prod.forall] at h
    have le (j) := le_of_forall_lt (h j)
    have a := le 0; have b := le 1; have c := le 2; have d := le 3
    simp [pow_succ] at a b c d; exact Complex.ext (by linarith) (by linarith)
  exact ⟨fun {u} m w => key fun _ => by simpa using (f.ofLabels t (Finset.mem_singleton_self _) 1 (one_mem _) u m w).mpr, fun h => key fun _ => f.twin t _ _ h⟩

end Approach

variable [IsRich E'] [IsRich Fn]

namespace TransportedApproach
variable (R : TransportedApproach X 𝒱) {x : CM.Special}

def Imitates (h : 𝔰.HasValues x) (t : NormOneGroup D FullAdeleRing) : Prop := ∀ L : R.Limit, X.Imitates h t L.gauss

abbrev Aims : Prop := letI := R.datum; R.A.Aims R.s

variable {R} {R' : TransportedApproach X 𝒱} {h : 𝔰.HasValues x} {t : NormOneGroup D FullAdeleRing} {f : C(Position, ℂ)} {p q : Position} {b : Bundle 𝓜} {y y' : ℕ × ℕ → ℝ}

theorem Linked.of {R : Bool → TransportedApproach X 𝒱} (k : ∀ p, (R p).Imitates h t ∧ (R p).Aims ∧ (R p).Sees f) (ne : f p ≠ f q) : Linked R :=
  ⟨⟨1, fun p => (one_mul (R p).s).symm ▸ (k p).2.1⟩, fun L => (X.change h).sampled (s := t) (Base.zeroEntropy 𝓜)
    (Position.isOpenQuotientMap.surjective.forall.2 fun g => ⟨g, fun p => (k p).1 (L p) g⟩), f, (k · |>.2.2), _, _, ne⟩

set_option maxHeartbeats 1000000 in
theorem Imitates.tendsto (k : R.Imitates h t) (k' : R'.Imitates h t) (aims : R.Aims) (aims' : R'.Aims) (sees : R.Sees f) (sees' : R'.Sees f) (ne : f p ≠ f q) {Z Z'}
    (cuts : R.Cuts S Z) (cuts' : R'.Cuts S Z') (r) (gives : (R.twist r).Gives Z b y) (gives' : (R'.twist r).Gives Z' b y') : Tendsto (y - y') (b.l.curry 𝒱) (𝓝 0) := by
  have link : Linked (Bool.rec R' R) := .of (h := h) (t := t) (Bool.rec ⟨k', aims', sees'⟩ ⟨k, aims, sees⟩) ne
  have key {R : Bool → TransportedApproach X 𝒱} (link : Linked R) {x : Bool → _} (h : ∀ p, ∃ Z, (R p).Cuts S Z ∧ ((R p).twist r).Gives Z b (x p)) :
      Tendsto (x true - x false) (b.l.curry 𝒱) (𝓝 0) := by
    choose Z c g using h; exact (link.twist r).tendsto (S := S) (Z := Z) (fun p => ⟨(c p).1, (c p).2⟩) g
  refine key link (x := Bool.rec y' y) ?_
  rintro (_ | _) <;> dsimp only; exacts [⟨Z', cuts', gives'⟩, ⟨Z, cuts, gives⟩]

theorem Gives.exists {Z} (h : R.Gives Z b y) (s) : ∃ y, ({ R with s } : TransportedApproach X 𝒱).Gives Z b y :=
  letI := R.datum
  let ⟨L, _⟩ := R.A.exists_limit univ_mem one_pos
  let ⟨F, p⟩ := L.exists_presented (s := s) b.late h.off b.wide fun i => h.out.choose_spec.1.cut (0, i)
  ⟨_, h.off, F, p, fun _ => rfl⟩

end TransportedApproach

namespace Aimed
variable (P : Aimed X 𝒱)

structure Rest where
  δ : Dˣ
  y : NormOneGroup D FullAdeleRing
  eq : letI := P.datum; (X.L.proj P.s).1.2 = (Alg.unitOf FullAdeleRing δ)⁻¹ * y.1 * offset P.A.G.c.𝔭 P.A.kind
  f : Position ≃ₜ Position
  apply (g) : f (.of g) = .of (G.conj (Alg.unitOf FullAdeleRing δ) g * y)
  law : MeasurePreserving f Position.haar Position.haar

omit [IsRich E'] [IsRich Fn] in
theorem nonempty_rest : Nonempty P.Rest := by
  let := P.datum
  have := P.pair; rw [P.first] at this
  obtain ⟨δ, y, e⟩ := exists_of_det ((C.W.artin _).unique (P.A.G.artin_conj (inv_mem_iff.1 P.A.mem.2.1.1) P.A.kind) this)
  obtain ⟨f, a, b⟩ := Position.exists_homeomorph δ⁻¹ y
  exact ⟨δ⁻¹, y, by simpa [mul_assoc] using e.symm, f, a, b⟩

namespace Rest
variable {P} (r : P.Rest)

abbrev symmetryApproach (s : Φ) : TransportedApproach X 𝒱 := letI := P.datum; ⟨P.A, s, r.f, r.law, _, _, r.apply⟩

omit [IsRich E'] [IsRich Fn] in
theorem form_eq {k : Position → ℂ} {a ψ} (f : IsForm a ψ) (e : ∀ g, k (.of g) = ψ (g.1 * (X.L.proj P.s).1.2)) :
    letI := P.datum; ∀ g, k (r.f.symm (.of g)) = ψ (g.1 * offset P.A.G.c.𝔭 P.A.kind) :=
  ((mul_right_surjective r.y).comp (G.conj (Alg.unitOf FullAdeleRing r.δ)).surjective).forall.2 fun g => by
    rw [Function.comp, ← r.apply, Homeomorph.symm_apply_apply, e, r.eq]; simp [mul_assoc, f.left]

omit [IsRich E'] [IsRich Fn] in
theorem sees {k : Position → ℂ} {φ} (h : P.HasForm φ) (e : ∀ g, k (.of g) = φ g.1) (s) : (r.symmetryApproach s).Sees k :=
  letI := P.datum; let ⟨_, _, _, f, t, eq⟩ := h; P.A.sees_form (r.form_eq f fun g => (e g).trans (eq _).symm) f t

omit [IsRich E'] [IsRich Fn] in
theorem cuts {k : Position → ℂ} {φ Z l} (h : P.IsLevel Z φ l) (e : ∀ g, k (.of g) = φ g.1) (s) : (r.symmetryApproach s).Cuts (peak k l) Z := by
  let := P.datum
  obtain ⟨ψ, _, _, f, t, eq, null, side⟩ := h
  have sees := r.sees ⟨_, _, _, f, t, eq⟩ e s
  exact ⟨.of_labels (P.A.labels_eq (k := (k <| r.f.symm ·)) (r.form_eq f fun g => (e g).trans (eq _).symm) l) (f.ofLabels t (Finset.mem_singleton_self _)) null side,
    fun m w => congrArg (· ∈ peak id l) (sees.level m w), fun t => congrArg (· ∈ peak id l) (sees.twin t)⟩

omit [IsRich E'] [IsRich Fn] in
theorem gives {Z F g u} (b : Bundle 𝓜) (act : 𝓕.act u = 𝓕.translate g) (one : (𝓕.scaling u).scale = 1) (off : P.Avoids b.B b.rel)
    (h : P.Presented Z b.v F b.l fun k => 𝓕.translate g (term 𝓜 b.B b.ψ (b.rel k))) : (r.symmetryApproach (u * P.s)).Gives Z b fun j =>
      P.far Z b.v F (𝓕.translate g (term 𝓜 b.B b.ψ (b.rel j.1))) j.2 / letI := P.datum; P.A.factor P.s := by
  let := P.datum
  have e : (𝓕.scaling (u * P.s)).scale = (𝓕.scaling P.s).scale := by rw [𝓕.scale_mul, one, one_mul]
  have div : Filling.Divisor.std n (P.A.widths (u * P.s) b.v) = P.div b.v := by rw [Approach.widths, e, X.ext.scaling_eq]; rfl
  refine ⟨off, F, ?_, fun j => ?_⟩ <;> simp only [Approach.Presented, Approach.far, Approach.factor, div, e, 𝓕.act.mul_apply, act]
  exact h

set_option maxHeartbeats 600000 in
theorem exists_plain : ∃ s, (r.symmetryApproach s).Aims ∧ (letI := P.datum; ∀ U, P.A.G.c.𝔭.place ∈ U → ∃ u, ∀ t, P.A.G.c.𝔭.full.slAt t = u → (r.symmetryApproach s).Imitates (X.hasSpecialPoints U) t) ∧
    ∀ {f : C(Position, ℂ)} {p q S} {Z : P.Side} {b y} (g), (r.symmetryApproach s).Sees f → f p ≠ f q → (∀ s, (r.symmetryApproach s).Cuts S Z) → (r.symmetryApproach (g * P.s)).Gives Z b y →
      ∃ z, (r.symmetryApproach (g * s)).Gives Z b z ∧ Tendsto (y - z) (b.l.curry 𝒱) (𝓝 0) := by
  let := P.datum
  obtain ⟨U, mem, α, mα, β, mβ, fα, fβ, prod⟩ := CM.conjugations.factor (inv_mem P.A.mem) P.A.G.c.𝔭.place
  obtain ⟨⟨a, ea⟩, ⟨b, eb⟩, o, plain⟩ := And.intro (X.onto ⟨_, CM.conjugations.mem_sym 𝔰 mα⟩) (And.intro (X.onto ⟨_, CM.conjugations.mem_sym 𝔰 mβ⟩)
    (X.onto (hecke 𝔰 P.A.G P.A.kind * P.A.sym)))
  obtain ⟨k, eq⟩ : ∃ k, a * (b * (k * o)) = P.s := ⟨(a * b)⁻¹ * P.s * o⁻¹, by group⟩
  have ab : X.L.proj (a * b) = P.A.sym⁻¹ := by rw [map_mul, ea, eb]; exact Subtype.ext congr(((($prod).1, ($prod).1), ($prod).2))
  have ek : (X.L.proj k).1 = (1, (Alg.unitOf FullAdeleRing r.δ)⁻¹ * r.y.1) := by
    obtain ⟨z, c : _ = P.A.z⟩ := CM.conjugations.central P.A.mem
    have comm (g) : P.A.z * g = g * P.A.z := c ▸ Units.ext (Algebra.commutes ..)
    rw [show k = (a * b)⁻¹ * P.s * o⁻¹ by rw [← eq]; group, map_mul, map_mul, map_inv, map_inv, ab, inv_inv, plain]
    refine Prod.ext (by simp [P.first.trans (congrArg (1, ·⁻¹) conj_pow), hecke, mul_assoc]) ?_
    change P.A.z * (X.L.proj P.s).1.2 * (offset _ _ * P.A.z)⁻¹ = _
    rw [comm, r.eq]; group
  have aims {a s} (e : (X.L.proj a).1.1.2 = (X.L.proj a).1.1.1) (h : P.A.Aims s) : P.A.Aims (a * s) := by
    rw [Approach.Aims, map_mul]; exact (mul_assoc ..).trans (congrArg₂ _ e h)
  have h₀ := aims (a := k) (by rw [ek]; rfl) (Approach.IsPlain.aims plain)
  have all (U) (m : P.A.G.c.𝔭.place ∈ U) : ∃ u, ∀ t, P.A.G.c.𝔭.full.slAt t = u → (r.symmetryApproach (k * o)).Imitates (X.hasSpecialPoints U) t := by
    obtain ⟨u, fix⟩ := P.A.G.c.exists_fixes_sl (x := (CM.torus U).conj r.δ) (CM.splits_torus m P.A.large) 0
    obtain ⟨t, e⟩ := ((mul_right_surjective r.y).comp (G.conj (Alg.unitOf FullAdeleRing r.δ)).surjective) ((Types.unlift P.A.G.c).symm (1, u))
    refine ⟨P.A.G.c.𝔭.full.slAt t, fun g same L => .adele (L.imitates plain _ ?_).1 ek r.apply⟩
    have key (g) : (Types.unlift P.A.G.c g).2.toGL = P.A.G.c.mat g.1 := by rw [← P.A.G.c.mat_lift, Types.lift_eq, ContinuousMulEquiv.symm_apply_apply]
    replace same : P.A.G.c.𝔭.full.glAt g.1 = P.A.G.c.𝔭.full.glAt t.1 := Units.ext congr($same.1)
    have := key ((Types.unlift P.A.G.c).symm (1, u))
    rw [ContinuousMulEquiv.apply_symm_apply, ← e] at this
    rw [key]; convert fix; rw [this]; simp [Local.Choice.mat, same]
  refine ⟨_, h₀, all, fun {f p q S Z B y} g sees ne cuts gives => ?_⟩
  obtain ⟨⟨z, low⟩, w, mid⟩ := And.intro (gives.exists (g * (k * o))) (gives.exists (g * a * (k * o)))
  obtain ⟨⟨u, i⟩, v, j⟩ := And.intro (all U mem) (all _ (Finset.mem_singleton_self _))
  replace i := i (P.A.G.c.𝔭.full.sl u) (by simp); replace j := j (P.A.G.c.𝔭.full.sl v) (by simp)
  have first := TransportedApproach.Imitates.tendsto (R := r.symmetryApproach (b * (k * o))) (fun L => (j L).conjugation mβ fβ (by rw [eb])) j (aims (by rw [eb]) h₀) h₀ sees sees ne (cuts _) (cuts _) (g * a)
    (show (r.symmetryApproach (g * a * (b * (k * o)))).Gives Z B y by rwa [mul_assoc, eq]) mid
  have second := TransportedApproach.Imitates.tendsto (R := r.symmetryApproach (a * (k * o))) (fun L => (i L).conjugation mα fα (by rw [ea])) i (aims (by rw [ea]) h₀) h₀ sees sees ne (cuts _) (cuts _) g
    (show (r.symmetryApproach (g * (a * (k * o)))).Gives Z B w by rwa [← mul_assoc g]) low
  exact ⟨z, low, by simpa using! first.add second⟩

end Rest
end Aimed
end SteinbergForms.Canonical
