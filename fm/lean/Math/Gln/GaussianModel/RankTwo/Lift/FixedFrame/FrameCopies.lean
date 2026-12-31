import Gln.GaussianModel.RankTwo.Lift.FixedFrame.ApproximateFrameBound
import Gln.GaussianModel.RankTwo.Heights.Frames.SmallFrames
import Gln.GaussianModel.MaassForms.Variety.Cut.Systems

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass ValuedField Heights Fixed

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {F G : Form 𝓛} {D D' X : Sys (Fun E)} {s s' : Multiset Member} {U : Set Site} {R : E.Sub Unit} {ξ μ : ℝ}

open Classical in
theorem Fixed.hull_one_le {V : Variety (Fun E) (Fin 2)} {y Λ} (x : X.Over V.const V.field) (p : 0 < y) (l : 0 ≤ Λ) :
    V.hull 1 (fun _ => y) Λ ≤ V.hull X (fun _ => y) Λ := le_of_forall_pos_le_add fun ε e => by
  obtain ⟨B, κ, b, _, h⟩ := V.exists_pad {(1, Λ), (X, Λ)} (fun _ => p) (half_pos e)
  have h₁ := (abs_le.1 (h (1, Λ) (by simp) .one l)).1
  have h₂ := (abs_le.1 (h (X, Λ) (by simp) x l)).2
  dsimp only at h₁ h₂
  grw [mul_one, Sys.hull_le_mul V.rich (Sys.Over.prod fun i _ => b.over i).source x (by positivity)] at h₁
  linarith

theorem Fixed.hull_le_of_degrees {t z κ H e} (h : IsUpperBaseAt S j t z D κ) (x : X ∈ t) (k : Degrees S j (fun _ => H) X) (l : z ≤ H) (p : z ≤ e) (o : e ≤ 1) :
    (D * X).hull (surface S j).const (H ^ 2 / e ^ 3 * κ) ≤ 14 * e * (H ^ 2 / e ^ 3 * κ) := by
  obtain ⟨d, ⟨_, _⟩, B, b, u⟩ := h.upper
  have _ := h.degree_pos.trans_le l
  have _ := h.degree_pos.trans_le p
  have i : H ≤ H / e := le_div_self (by positivity) ‹_› o
  replace u := u X x k.over (H / e) (by linarith) (H ^ 2 / e ^ 3) (by positivity)
  have a := hull_one_le (b.mul k).over (by positivity : 0 < H / e) (sq_nonneg (H / e + 2 * H))
  rw [Variety.hull_one _ (fun _ => by positivity) (sq_nonneg _), Fin.prod_univ_two, ← sq, min_eq_left (by gcongr; linarith)] at a
  grw [(b.mul k).hull_le (μ := (H / e + 2 * H) ^ 2) (η := 4 * e) (by positivity) (by rw [← sq]; gcongr ?_ ^ 2; linarith)
    (le_trans (by field_simp; nlinarith [pow_pos ‹0 < e› 3]) a) (by positivity), div_le_iff₀ h.pos, p] at u
  · refine u.trans ((mul_le_mul_of_nonneg_right ?_ h.pos.le).trans_eq (mul_assoc ..))
    field_simp
    nlinarith
  · exact h.pos.le

namespace Form

private theorem ext' (h : F.sites = G.sites ∧ F.N = G.N ∧ F.A = G.A ∧ F.L = G.L ∧ F.B = G.B ∧ F.sys = G.sys ∧ F.rank = G.rank ∧ F.deg = G.deg ∧
    F.gen = G.gen ∧ F.count = G.count) : F = G := by cases F; cases G; simpa using h

instance inst : One (Form 𝓛) := ⟨.const 𝓛 ∅ ⊤⟩

theorem one_def : (1 : Form 𝓛) = .const 𝓛 ∅ ⊤ := rfl

instance : CommMonoid (Form 𝓛) where
  one_mul _ := ext' (by simp [one_def, neutralLat, funext_iff])
  mul_one _ := ext' (by simp [one_def, neutralLat, funext_iff])
  mul_assoc _ _ _ := ext' (by simp [Set.union_assoc, inf_assoc, sup_assoc, mul_assoc, add_assoc, funext_iff])
  mul_comm _ _ := ext' (by simp [Set.union_comm, inf_comm, sup_comm, mul_comm, add_comm, funext_iff])

@[simp] theorem space_mul (F G : Form 𝓛) (u) : (F * G).space u = F.space u * G.space u := Space.ext rfl (by simp) rfl rfl

abbrev whole (F : Form 𝓛) : Sys (Fun E) := Maass.sys (Fun.const E F.N) F.A

structure HasRel (F : Form 𝓛) (R : E.Sub Unit) (ξ μ : ℝ) : Prop where
  le : R ≤ F.N
  on_sites : On F.sites R
  exc_le : exc F.N R ≤ (1 + ξ) * μ * F.rank
  share_le : exc (Fun.const E R) F.A ≤ ξ * F.rank

namespace Valid
variable (f : F.Valid)
include f

theorem amb_is_space (u) : (F.amb u).Is (F.space u) := ⟨f.space u, rfl, f.lat.trans (lat_emb f.neutral u).symm, rfl, rfl⟩

theorem reduces_space (u) : 𝓛.Reduces u F.whole (F.space u).toSample₂ := (f.values u).reduces _

theorem share_space (u R) : 𝓛.Q.w.share (F.space u).kernel (𝓛.emb u R) = exc (Fun.const E R) F.A := (f.values u).share_emb (by simp) R

theorem whole_mul (g : G.Valid) (d : Disjoint F.sites G.sites := by sites) : (F * G).whole = F.whole * G.whole := by
  rw [whole, whole, whole, Cut.sys_mul (by sites)]; simp

theorem rawHull_eq {Λ} (l : 0 ≤ Λ) : rawHull (surface S j).const Λ (Fun.const E F.N) F.A = F.whole.hull (surface S j).const Λ * F.rank := by
  rw [← f.rank_eq, mul_comm, Cut.excess_mul_hull_eq_rawHull (by simp) l]

theorem exists_rel (h : Heights.Fits S j (ξ / 2) μ F.whole) (p : 0 < ξ) (o : ξ ≤ 1) (q : 0 < μ) (H) :
    ∃ R, F.HasRel R ξ μ ∧ ((∀ i, 𝓛.HasSize i H F.whole) → 𝓛.BothSizesLeCost (18 * μ / ξ * (H * F.rank)) R) := by
  obtain ⟨Λ, l, m, a, b⟩ : ∃ Λ > 0, Λ ≤ 2 * μ / ξ ∧ F.whole.hull (surface S j).const (2 * Λ) ≤ (1 + ξ) * μ ∧ F.whole.hull (surface S j).const (2 * Λ) ≤ ξ * Λ := by
    obtain ⟨Λ, l, a, b⟩ := h.hull
    have k : F.whole.hull (surface S j).const (2 * min (Λ / 2) (2 * μ / ξ)) ≤ F.whole.hull (surface S j).const Λ :=
      Sys.hull_mono (by positivity) (by linarith [min_le_left (Λ / 2) (2 * μ / ξ)])
    refine ⟨_, by positivity, min_le_right (Λ / 2) _, by nlinarith, k.trans ?_⟩
    rw [mul_min_of_nonneg _ _ p.le, mul_div_cancel₀ _ p.ne']
    exact le_min (by linarith) (by nlinarith)
  have r := f.rank_pos
  have k {Λ' R} (i : Λ' ∈ Set.Icc Λ (2 * Λ)) (h : IsMinimiser (surface S j).const Λ' (Fun.const E F.N) F.A (Fun.const E R)) (o : On F.sites R) :
      F.HasRel R ξ μ := by
    have e := h.eq.ge
    grw [f.rawHull_eq h.nonneg, Sys.hull_mono h.nonneg i.2, ← i.1, show exc (Fun.const E F.N) (Fun.const E R) = exc F.N R by simp] at e
    exact ⟨by simpa using h.le, o, by grw [a] at e; linarith [mul_nonneg l.le (exc_nonneg (Fun.const E R) F.A)],
      le_of_mul_le_mul_left (by grw [b] at e; linarith [exc_nonneg F.N R]) l⟩
  by_cases s : ∀ i, 𝓛.HasSize i H F.whole
  · obtain ⟨Λ', i, R, -, h, o, c⟩ := 𝓛.exists_minimiser f.neutral (fun i => (Sizes.hasSize_sys.1 (s i)).2.2.2) l
    have := (s 0).nonneg
    exact ⟨R, k i h (o _ f.source_on f.kernel_on), fun _ i => (c i).mono (by grw [f.rank_eq, m]; exact le_of_eq (by ring))⟩
  have h := isMinimiser (const_mem S j F.N) l.le F.A
  obtain ⟨R, -, e⟩ := (surface_const S j).le h.mem
  replace e : Fun.const E R = _ := e
  exact ⟨R, k ⟨le_rfl, by linarith⟩ (e ▸ h) (by simpa [← e] using on_minimiser (k := (surface S j).const) (N := Fun.const E F.N) l.le (by sites) f.kernel_on),
    s.elim⟩

end Valid

theorem HasRel.space (h : F.HasRel R ξ μ) (f : F.Valid) (u) : (F.space u).IsRel 𝓛.Q.w (𝓛.emb u R) ξ μ :=
  ⟨f.space u, by sites [h.2], by simpa using h.3, f.share_space u R ▸ h.4⟩

namespace Is
variable (f : F.Is D s)
include f

protected theorem mul (g : G.Is D' s') (d : Disjoint F.sites G.sites := by sites) : (F * G).Is (D * D') (s + s') := by
  refine ⟨by valid, (f.1.whole_mul g.1).trans (by rw [whole, whole, f.eq, g.eq, prod_add, mul_mul_mul_comm]), fun u => ?_⟩
  obtain ⟨⟨M, a, e⟩, N, b, e'⟩ := And.intro (f.plain u) (g.plain u)
  exact ⟨_, a.mul b, by rw [space_mul, Space.toSample_mul (f.1.space u) (g.1.space u) d, e, e', Huge.plain_add, mul_mul_mul_comm]⟩

theorem reduces (u) : 𝓛.Reduces u (D * Heights.prod S j s) (F.space u).toSample₂ := f.eq ▸ f.1.reduces_space u

theorem absorb : F.Is (D * Heights.prod S j s) 0 := ⟨f.1, by simpa using f.eq, fun u => ⟨_, (f.reduces u).isLattice, (mul_one _).symm⟩⟩

end Is

theorem is_one : (1 : Form 𝓛).Is 1 0 := ⟨.const Set.countable_empty (Class.top _) (Class.top _) (by simp), by simp [one_def]; rfl,
  fun _ => ⟨1, .one, by simp [one_def, Space.toSample₂, Points.Sample.plain]; rfl⟩⟩

@[simps] def basic (F : Form 𝓛) (deg : Bool → ℝ) (g : ℕ) : Form 𝓛 := { F with sys := F.whole, deg, gen := g, count := 1 }

theorem Is.basic (f : F.Is D s) {deg} (l : 0 ≤ deg) (g) : (F.basic deg g).Is D s :=
  ⟨{ f.1 with amb := fun u => { f.1.amb u with deg_nonneg := l }, sys := ⟨⊤, Class.top _, by rw [Lax.map_top]; exact (mul_one _).symm⟩ }, f.2, f.3⟩

theorem Valid.amb_basic_eq_factor (f : F.Valid) (deg g u) : (F.basic deg g).amb u = factor (F.space u) deg g := Amb.ext rfl (f.amb_is_space u).3 rfl rfl rfl rfl rfl

theorem exists_is (x : D.Over (𝓛.neutral.image (Fun.const E)) (surface S j).field) (s) (c : U.Countable) : ∃ F : Form 𝓛, F.Is D s ∧ Disjoint U F.sites := by
  induction s using Multiset.induction with
  | empty =>
    obtain ⟨N, A, T, -, d, o, o', rfl⟩ := D.exists_off c
    obtain ⟨⟨N, n, rfl⟩, a, p⟩ := Sys.over_sys.1 x
    obtain ⟨F, f, d, rfl, rfl, -⟩ := exists_values (𝓛 := 𝓛) 0 0 n a p c (On.mono (by simpa using o) d.subset_compl_left) (by sites) le_rfl
    exact ⟨F, ⟨f, (mul_one _).symm, fun u => ⟨_, (f.reduces_space u).isLattice, (mul_one _).symm⟩⟩, d⟩
  | cons m s h =>
    obtain ⟨F, f, _⟩ := h
    obtain ⟨g, -, d⟩ := exists_perm_disjoint Set.countable_empty S.countable (c.union f.1.countable) (by simp)
    let G : Form 𝓛 := ⟨g '' S.sites, ⊤, perm g (fn S j (S.member m)), neutralLat 𝓛 ⊤, fun u z => perm g (𝓛.Q.value z (m * ratio u)),
      Maass.sys ⊤ (fn S j (S.member m)), 1 / 2, 0, 0, 0⟩
    have e : G.whole = Maass.sys ⊤ (fn S j (S.member m)) := by simpa [G, whole] using sys_perm g ⊤ (fn S j (S.member m))
    have k : G.Is 1 {m} := ⟨⟨fun u => ⟨S.countable.image _, by dsimp [G]; sites, fun z => On.image (𝓛.Q.on_value ..) g, inf_le_right,
      fun z => by norm_num [G, excess_eq_rank_sub_rank_inf₂, 𝓛.Q.rk_value], one_half_pos, fun _ => le_rfl⟩, Class.top _, ((𝓛.members.choose_spec.2 0 m).perm g).field, Class.top _,
      On.image ((fn S j).on (S.on_member m)) g, rfl, fun u => (Huge.Values.member m).perm g, ⊤, Class.top _, e.trans (by rw [Lax.map_top]; exact (mul_one _).symm)⟩,
      by simpa [Heights.prod] using e, fun u => ⟨1, .one, by
        simpa [G, Space.toSample₂, Points.Sample.plain, Points.Sample.member, space] using sampled_perm g ⊤ fun z => 𝓛.Q.value z (m * ratio u)⟩⟩
    have _ : Disjoint G.sites (U ∪ F.sites) := d.symm
    exact ⟨G * F, by simpa using k.mul f, by sites⟩

end Form
end RankTwoForms.Lift
