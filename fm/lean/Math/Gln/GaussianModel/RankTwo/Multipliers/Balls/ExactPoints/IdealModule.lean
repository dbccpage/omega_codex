import Gln.GaussianModel.RankTwo.Multipliers.Balls.ExactPoints.SubsheafSections

noncomputable section
namespace RankTwoForms.Exact
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf Set

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {ι κ : Type} [Finite ι] [Finite κ] {T U : Set Site} {ξ : S.SystemClass₂} {D D' J J' Y : (Fun k).Sub ι}
  {C N A X M B : (Fun k).Sub Unit}

theorem pow_le_of_forall (h : ∀ f : Mat Unit ι, X ≤ Y.comap f) : X.pow ι ≤ Y := fun x m => by
  classical
  have := Fintype.ofFinite ι
  convert sum_mem (t := .univ) fun i _ => mem_comap.1 (h (.extend fun _ => i) (mem_pow.1 m i))
  ext; simp [Function.extend_def]

variable (ξ C N A) in
def length : ℝ := dot ξ (S.poles (N ⊓ A)) - dot ξ (S.poles (C ⊓ A))

variable (ξ T C N A) in
structure Meets : Prop where
  part : S.V.const C
  source : S.V.const N
  kernel : S.V.Subsheaf A
  on_part : On T C
  on_source : On T N
  on_kernel : On T A
  le : C ≤ N
  ge : N ≤ C ⊔ A
  pos : 0 < length ξ C N A

theorem Meets.tendsto {I P l} {t : I → Term S P} (m : Meets T ξ C N A) (h : IsCurve ξ l t) (d : Disjoint T P) : Tendsto
    (fun j => (rk (N ⊓ (t j).source) - rk (N ⊓ (t j).source ⊓ ((t j).sections A ⊔ C ⊓ (t j).source))) / (t j).unit) l (𝓝 (length ξ C N A)) := by
  simpa only [Lin.Sub.pow_unit, excess_eq_rank_sub_rank_inf₂, length] using
    h.tendsto_excess₂ m.part m.kernel (by sites [m.on_part]) (by sites [m.on_kernel]) m.source (by sites [m.on_source]) m.le m.ge

variable (ξ T C N A) in
structure Model extends Meets T ξ C N A where
  nef : Nef ξ
  I : Type
  𝒰 : Ultrafilter I
  (pad sites : Set Site)
  countable : sites.Countable
  disjoint : Disjoint T pad
  subset : T ∪ pad ⊆ sites
  term : I → Term S pad
  curve : IsCurve ξ 𝒰 term
  cancel (j) : Cancel (T ∪ pad) (N ⊓ (term j).source ⊓ ((term j).sections A ⊔ C ⊓ (term j).source)) (N ⊓ (term j).source)
  new (j) : (cancel j).new ⊆ sites

theorem Meets.nonempty [IsRich k] (m : Meets T ξ C N A) (n : Nef ξ) (c : T.Countable) : Nonempty (Model T ξ C N A) := by
  obtain ⟨P, I, l, t, d, _, h⟩ := exists_isCurve n c
  have s := c.union h.countable
  obtain ⟨R, r, -, room⟩ := exists_room s
  let E (j) := N ⊓ (t j).source
  let E' (j) := E j ⊓ ((t j).sections A ⊔ C ⊓ (t j).source)
  let J := (j : I) × {c : Cancel (T ∪ P) (E' j) (E j) // c.new ⊆ R}
  have : (l.comap fun j : J => j.1).NeBot := NeBot.comap_of_range_mem ‹_› <| ((m.tendsto h d).eventually_const_lt m.pos).mono fun j p => by
    have e : On (T ∪ P) (E j) := by unfold E; sites [m.on_source, (t j).on_source]
    have e' : On (T ∪ P) (E' j) := by unfold E'; sites [m.on_part, (t j).on_source, (t j).on_sections m.on_kernel]
    obtain ⟨c, -⟩ := exists_cancel (lt_of_le_of_ne inf_le_left fun q : E' j = E j => p.ne' (by change (rk (E j) - rk (E' j)) / _ = _; simp [q])) s e' e s
    obtain ⟨g, f, i⟩ := room _ c.countable c.disjoint
    exact ⟨⟨j, c.copy g (Site.image_of_fix f) (On.fixed e' f) (On.fixed e f), i⟩, rfl⟩
  exact ⟨m, n, J, .of (l.comap fun j : J => j.1), P, _, s.union r, d, subset_union_left, (t ·.1),
    ⟨h.countable, fun a b c d e => (h.out a b c d e).comp (tendsto_comap.mono_left (Ultrafilter.of_le _))⟩, (·.2.1), fun j => j.2.2.trans subset_union_right⟩

namespace Model
variable (m : Model T ξ C N A)

def image (J : (Fun k).Sub ι) : (FieldUltrapower m.𝒰 (Fun k)).Sub ι := ulim m.𝒰 fun j => (m.cancel j).down J

def value (Y : (Fun k).Sub ι) : (FieldUltrapower m.𝒰 (Fun k)).Sub ι := ulim m.𝒰 fun j => (m.cancel j).down ((m.term j).sections (A.pow ι ⊔ Y))

instance : HasLim fun j => (m.cancel j).down J :=
  let ⟨_, u, _⟩ := exists_on J; .of_on (u.union m.countable) fun j => by sites [m.new j, m.subset]

instance : HasLim fun j => (m.cancel j).down ((m.term j).sections Y) :=
  let ⟨_, u, o⟩ := exists_on Y; .of_on (u.union m.countable) fun j => by sites [m.new j, m.subset, (m.term j).on_sections o]

theorem image_off (o : On m.sitesᶜ J) : m.image J = udiag _ _ J := by
  simp only [image, fun j => (m.cancel j).down_off (Y := J) (by sites [m.new j, m.subset]), ulim_const_eq_ultrapowerDiagonal]

@[simp] theorem image_bot : m.image (⊥ : (Fun k).Sub ι) = ⊥ := by simp [image]
@[simp] theorem image_top : m.image (⊤ : (Fun k).Sub ι) = ⊤ := by simp [image]

theorem image_sup (x : On (T ∪ m.sitesᶜ) X) (y : On (T ∪ m.sitesᶜ) M) (l : X ≤ N) (l' : M ≤ N) : m.image (X ⊔ M) = m.image X ⊔ m.image M := by
  simp only [image, ← ultralimit_sup]
  congr 1; ext1 j
  have := m.new j; have := m.subset; have := m.disjoint; have := (m.term j).on_source
  have e {X} (l : X ≤ N) : (m.cancel j).down X = (m.cancel j).down (X ⊓ (m.term j).source) := by
    rw [← Cancel.down_inf_source]; congr 1; rw [Lin.Sub.pow_unit]; order
  rw [e l, e l', e (sup_le l l'), Indep.sup_inf (by sites) (by sites), Cancel.down_sup _ (by sites) (by sites) (by rw [Lin.Sub.pow_unit]; order)]

theorem value_le {Z : (Fun k).Sub κ} {f : Mat ι κ} (l : Y ≤ Z.comap f) : m.value Y ≤ (m.value Z).comap f := by
  rw [value, value, ← ultralimit_comap]
  refine ultralimit_mono₄ (.of_forall fun j => ?_)
  rw [← Cancel.down_sup_kernel _ (Term.sections _ (_ ⊔ Z)), ← Cancel.down_comap _ le_sup_right]
  exact Cancel.down_mono _ ((Term.sections_le _ (sup_le ((pow_le_comap _ f).trans (comap_mono _ le_sup_left)) (l.trans (comap_mono _ le_sup_right)))).trans
    (comap_mono _ le_sup_left))

theorem value_perm {g : Equiv.Perm Site} (h : ∀ s ∈ m.sites, g s = s) (Y : (Fun k).Sub ι) : m.value (perm g Y) = perm g (m.value Y) := by
  have s := m.subset
  rw [value, value, ← ultralimit_perm]
  congr 1; ext1 j
  rw [Cancel.perm_down _ fun x i => h x (union_subset s (m.new j) i), ← Term.sections_perm _ fun x i => h x (s (.inr i))]
  simp [On.fixed m.on_kernel fun x i => h x (s (.inl i))]

theorem tendsto_excess₂ (o : On (T ∪ m.sitesᶜ) J) (o' : On (T ∪ m.sitesᶜ) J') (y : On m.sitesᶜ Y) : Tendsto (fun j => letI t := m.term j
    exc (J' ⊓ N.pow ι ⊓ t.source.pow ι) (t.sections (A.pow ι ⊔ Y) ⊔ (C.pow ι ⊔ J ⊓ N.pow ι) ⊓ t.source.pow ι) / t.unit) m.𝒰
      (𝓝 (exc (m.image J') (m.value Y ⊔ m.image J) * length ξ C N A)) := by
  simp only [image, value, ← ultralimit_sup]
  refine ((tendsto_exc_ultralimit ..).mul (m.toMeets.tendsto m.curve m.disjoint)).congr fun j => ?_
  have := m.new j; have := m.subset; have := m.disjoint; have := (m.term j).on_source; have := m.on_source
  have := (m.term j).on_sections (Y := A.pow ι ⊔ Y) (U := T ∪ m.sitesᶜ) (by sites [m.on_kernel])
  have l : ((m.term j).sections A).pow ι ≤ (m.term j).sections (A.pow ι ⊔ Y) :=
    pow_le_of_forall fun f => Term.sections_le _ ((Lin.Sub.pow_unit A).ge.trans ((pow_le_comap _ f).trans (comap_mono _ le_sup_left)))
  rw [← Cancel.down_inf_source _ J, sup_comm (Cancel.down ..), ← Cancel.down_sup _ (by sites) (by sites) inf_le_right, Cancel.excess_down _ (by sites) (by sites),
    div_mul_div_cancel₀ (m.cancel j).pos.ne', sup_inf_pow (by sites [m.on_part]) (by sites)]
  have : C.pow ι ≤ N.pow ι := by grw [m.le]
  simp only [pow_inf, pow_sup, inf_assoc]
  congr 2; order

theorem excess_mul_length_le_dot_poles_sub (s : S.V.Subsheaf Y) (y : On m.sitesᶜ Y) (o : On m.sitesᶜ J) (o' : On m.sitesᶜ J') (c : S.V.const D) (c' : S.V.const D') (d : On m.padᶜ D) (d' : On m.padᶜ D')
    (lo : D ≤ D') (hi : D' ≤ D ⊔ (A.pow ι ⊔ Y)) (l : D ≤ C.pow ι ⊔ J ⊓ N.pow ι) (l' : J' ⊓ N.pow ι ≤ D') :
    exc (udiag _ _ J') (m.value Y ⊔ udiag _ _ J) * length ξ C N A ≤ dot ξ (S.poles (D' ⊓ (A.pow ι ⊔ Y))) - dot ξ (S.poles (D ⊓ (A.pow ι ⊔ Y))) := by
  rw [← m.image_off o, ← m.image_off o']
  exact le_of_tendsto_of_tendsto' (m.tendsto_excess₂ (On.inr o) (On.inr o') y)
    (m.curve.tendsto_excess₂ c (Class.sup _ (Class.pow _ m.kernel) s) d (by sites [m.subset, m.disjoint, m.on_kernel]) c' d' lo hi)
    fun j => div_le_div_of_nonneg_right (excess_mono₃ (inf_le_inf_right _ l') (sup_le_sup_left (inf_le_inf_right _ l) _)) (m.term j).pos.le

theorem corank_eq (s : S.V.Subsheaf Y) (y : On m.sitesᶜ Y) (o : On (T ∪ m.sitesᶜ) J) (c : S.V.const J) (lo : C.pow ι ≤ J) (hi : J ≤ N.pow ι) :
    (Nat.card ι - rk (m.value Y ⊔ m.image J)) * length ξ C N A = dot ξ (S.poles (N.pow ι ⊓ (A.pow ι ⊔ Y))) - dot ξ (S.poles (J ⊓ (A.pow ι ⊔ Y))) := by
  have t := m.tendsto_excess₂ o (Class.top _) y
  simp only [top_inf_eq, inf_eq_left.2 hi, sup_eq_right.2 lo, image_top, excess_of_ge₂ le_top, rk_top] at t
  have := m.subset; have := m.disjoint
  exact tendsto_nhds_unique t (m.curve.tendsto_excess₂ c (Class.sup _ (Class.pow _ m.kernel) s) (by sites) (by sites [m.on_kernel]) (Class.pow _ m.source)
    (by sites [m.on_source]) hi (by grw [m.ge, pow_sup]; order))

@[simp] theorem image_part : m.image (C.pow ι) = ⊥ := by
  rw [image, ← ultralimit_bot]
  congr 1; ext1 j
  rw [← Cancel.down_inf_source, eq_bot_iff, ← (m.cancel j).down_kernel, ← pow_inf]
  gcongr 2; order

theorem rk_value (s : S.V.Subsheaf Y) (y : On m.sitesᶜ Y) : rk (m.value Y) = rk Y := by
  have e := m.corank_eq s y (J := C.pow ι) (by sites [m.on_part]) (Class.pow _ m.part) le_rfl (by grw [m.le])
  have p {X} (c : S.V.const X) (o : On T X) := poles_pow c m.kernel s m.countable (by sites [m.subset]) (by sites [m.subset, m.on_kernel]) y
  have : exc N A = exc C A := by have := m.le; have := m.ge; rw [exc, exc, show N ⊔ A = C ⊔ A by order]
  simp only [image_part, sup_bot_eq, p m.part m.on_part, p m.source m.on_source, dot_add_right, dot_smul_right, this] at e
  exact mul_right_cancel₀ m.pos.ne' (by unfold length at *; linarith)

theorem value_const (c : S.V.const Y) (y : On m.sitesᶜ Y) : m.value Y = udiag _ _ Y := by
  have e := m.excess_mul_length_le_dot_poles_sub (subsheaf_const c) y (Class.bot _) y (Class.bot _) c (Class.bot _) (by sites [m.subset]) bot_le (by order) bot_le inf_le_left
  rw [inf_eq_left.2 le_sup_right, poles_const c] at e
  have l : udiag _ _ Y ≤ m.value Y := excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' (nonpos_of_mul_nonpos_left (by simpa using e) m.pos))
  exact (eq_of_le_of_rk_le l (by simp [m.rk_value (subsheaf_const c) y])).symm

theorem excess_sub_mul_length_eq_length (kx : S.V.const X) (km : S.V.const M) (s : S.V.Subsheaf B) (x : On m.sitesᶜ X) (o : On m.sitesᶜ M) (b : On m.sitesᶜ B) (l : X ≤ M) (l' : B ≤ M) :
    (exc M B - exc (udiag _ _ X) (m.value B)) * length ξ C N A = length ξ (C ⊓ M ⊔ N ⊓ X) (N ⊓ M) (A ⊔ B) := by
  have ⟨kc, kn, sa, c, n, a, le, ge, p⟩ := m.toMeets
  have := m.subset; have := m.disjoint
  have g : N ⊓ M ≤ C ⊓ M ⊔ A := by grw [ge, Indep.sup_inf (by sites) (by sites)]; order
  have u := m.excess_mul_length_le_dot_poles_sub (J := ⊥) (D := C ⊓ M) (D' := C ⊓ M ⊔ N ⊓ X) s b (by sites) x (by in_class) (by in_class) (by sites) (by sites)
  have v := m.excess_mul_length_le_dot_poles_sub (D := C ⊓ M ⊔ N ⊓ X) (D' := N ⊓ M) s b x o (by in_class) (by in_class) (by sites) (by sites)
  simp only [Lin.Sub.pow_unit, Lax.map_bot, sup_bot_eq] at u v
  have u := u le_sup_left (by order) (by order) (by order)
  have v := v (by order) (by order) (by order) (by order)
  have w := mul_le_mul_of_nonneg_right (rk_le_rk_add_excess (udiag _ _ M) (m.value B)) p.le
  rw [m.rk_value s b, Emb.rk_eq] at w
  rw [Hulls.exc_sup_eq_sub_of_le (by simpa using l)] at v
  have e : exc N A = exc C A := by rw [exc, exc, show N ⊔ A = C ⊔ A by order]
  have q {X} (c : S.V.const X) (_ : On T X) := poles_mul c km sa s (by sites) (by sites) o b
  simp only [length, q kc c, q kn n, dot_add_right, dot_smul_right, e, excess_of_ge₂ l'] at u v w ⊢
  linarith

end Model
end RankTwoForms.Exact
