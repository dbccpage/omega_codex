import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.Main

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Interior
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Filter Finset Model Model.Over
open Grand.Limit (Divisors)
open Products (GradedSubmodules Shifted)
open Products.Rough (ex dm HasLengths ex_eq dim_map_eq_sub_dim_inf_ker dim_submodule_mono convex_of convex_add convex_smul convex_nsmul)
open Transport (IsAmple)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b c e o : Deg H} {s t : Y.Ring}

local notation "𝐡" => Tests.Space.polar H
local notation "Cvx" => Grand.Limit.IsConvex

open GaussianFoundations Grand Grand.Variety
open Matrix (mulVec_mulVec)
open scoped Matrix
open FormsAsCovers.Summit.Products (power)

theorem isMultiple_power (h : IsPlain M) (n) : IsMultiple (n : ℕ) M (power M (Fin n)) := fun α β _ _ a b x => by
  have := h.space
  let e {ι : Type} (M : ι → ModuleCat.{0} Y.Cᵐᵒᵖ) : (∀ i, Fin n → M i) ≃ₗ[Y.Cᵐᵒᵖ] Fin n → ∀ i, M i := ⟨⟨⟨Function.swap, fun _ _ => rfl⟩, fun _ _ => rfl⟩, Function.swap, fun _ => rfl, fun _ => rfl⟩
  rw [show blockRank (power M (Fin n)) a b x = Yoneda.len (.piMap fun _ : Fin n => Model.block M a b x) from Yoneda.len_congr (e (M.obj <| a ·)) (e (M.obj <| b ·))
    fun v => funext₂ fun k j => by simp [e, Model.block, Function.swap], Yoneda.len_piMap, Fin.sum_const, nsmul_eq_mul]; rfl

theorem exists_conj [Countable ι] (γ : Laurent.Sym) (s : ι → Y.Ring) : ∃ θ ∈ Y.all.sec 0, ∃ θ' ∈ Y.all.sec 0, ∀ i, θ * s i * θ' = γ • s i := by
  have this n : ∃ θ ∈ (Y.tower.X n).𝒜 0, ∃ θ' ∈ (Y.tower.X n).𝒜 0, ∀ i, θ * s i n * θ' = γ • s i n := by
    obtain ⟨f, all⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range (s · n))
    obtain ⟨_, ⟨θ, rfl⟩, -, e⟩ := Serves.out (K := UltraPower Y.K late) γ ∅ f Set.countable_empty (by simp)
    have i : emb _ (Y.tower.X n).Lim θ.1 * emb _ _ θ⁻¹.1 = 1 := by rw [← _root_.map_mul, θ.mul_inv, _root_.map_one]
    refine ⟨_, (Y.tower.X n).const_mem θ, _, (Y.tower.X n).const_mem θ⁻¹.1, fun j => ?_⟩
    obtain ⟨k, (q : _ = s j n)⟩ := all ⟨j, rfl⟩
    exact q ▸ (congrArg (· * _) (e k)).trans ((_root_.mul_assoc ..).trans ((congrArg _ i).trans (_root_.mul_one _)))
  choose θ a θ' b e using this
  exact ⟨θ, (FormsAsCovers.Tests.Tower.mem_sec Y.tower.zero).2 (.of_mem a), θ', (FormsAsCovers.Tests.Tower.mem_sec Y.tower.zero).2 (.of_mem b), fun i => funext (e · i)⟩

theorem isMultiple_spread (h : IsPlain M) : IsMultiple 1 M (spread M) := fun α β _ _ a b x => by
  have := h.space
  choose s mem eq using fun j i => Model.exists_part (a i) (b j) (x j i)
  let f (s : β → α → Y.Ring) := Model.block M a b fun j i => Y.all.of (b j - a i) (s j i)
  have val s v j : f s v j = ∑ i, mul M (a i) (b j) (s j i) (v i) := by simp [f, Model.block]
  have le {s : β → α → _} (m : ∀ j i, s j i ∈ Y.all.sec ↑(b j - a i)) (γ : Laurent.Sym) : dm (f (γ • s)).range ≤ dm (f s).range := by
    obtain ⟨θ, p, θ', q, e⟩ := exists_conj (Y := Y) γ s.uncurry
    refine le_trans (dim_submodule_mono ?_) ((dim_map_eq_sub_dim_inf_ker (.piMap fun j => (mul M (b j) (b j) θ).hom) _).trans_le (sub_le_self _ ENNReal.toReal_nonneg))
    rintro _ ⟨v, rfl⟩
    refine ⟨_, ⟨fun i => mul M (a i) (a i) θ' (v i), rfl⟩, funext fun j => ?_⟩
    rw [LinearMap.coe_piMap, Pi.map_apply, val, val, map_sum]; refine sum_congr rfl fun i _ => ?_
    rw [mul_mul (by simpa using q) (m j i)]
    exact (mul_mul (Y.all.mul_mem_sub (by simpa using q) (m j i)) (by simpa using p) _).trans congr(mul M _ _ $((mul_assoc ..).symm.trans (e (j, i))) (v i))
  obtain ⟨γ, e⟩ := exists_move_on TestsBoundedBy.even (Set.countable_range fun p : β × α × ℕ => s p.1 p.2.1 p.2.2)
  have same v : (unspread M _ <| Model.block (spread M) a b x v ·) = f (γ • s) (unspread M _ <| v ·) := funext fun j => by
    rw [val, Model.block, LinearMap.pi_apply, LinearMap.sum_apply, map_sum]; refine sum_congr rfl fun i _ => ?_
    rw [eq, show (γ • s) j i = Y.toEven (s j i) from funext fun n => (e _ ⟨(j, i, n), rfl⟩).symm]; exact unspread_mul M (mem j i) _
  rw [one_mul, show blockRank M a b x = dm (f s).range by simp only [blockRank, Model.block, eq]; rfl,
    ← (le mem γ).antisymm (by simpa using le (s := γ • s) (Y.hasSwaps.copy γ <| mem · ·) γ⁻¹)]
  refine congrArg ENNReal.toReal (Free.Rk_transport (MulSemiringAction.toRingEquiv _ Y.C regroup⁻¹) (.piCongrRight (unspread M <| b ·)) (fun _ _ => rfl) (fun _ => ?_) fun _ => by exact .rfl).symm
  exact exists_congr fun v => (same v).symm.congr_left

theorem exists_isRegular_surjective_of_isTaut {V : Y.Mod H} (h : IsTaut M) (reg : IsRegular M) (k : IsTaut V) (f : M ⟶ V) (onto : ∀ a, Function.Surjective (f.app a)) {w : ℝ} (pos : 0 < w) :
    ∃ (W Q : Y.Mod H) (g : W ⟶ Q) (_ : Odd Q), IsMultiple w V Q ∧ IsTaut Q ∧ IsMultiple w M W ∧ IsTaut W ∧ IsRegular W ∧ ∀ a, Function.Surjective (g.app a) := by
  wlog le : w ≤ 1 generalizing M V w
  · obtain ⟨n, l⟩ := exists_nat_ge w
    have t {M : Y.Mod H} (h : IsTaut M) := h.of_reach (Summit.Products.Lat.isPlain_power (Fin n) h.1) (isMultiple_power h.1 n).reach
    have m {M Q : Y.Mod H} (h : IsTaut M) (m : IsMultiple (w / n) (power M (Fin n)) Q) : IsMultiple w M Q := fun _ _ _ _ _ _ _ => by
      rw [m, isMultiple_power h.1, ← mul_assoc, div_mul_cancel₀ _ (pos.trans_le l).ne']
    obtain ⟨W, Q, g, S, a, b, c, r⟩ := this (t h) (Summit.Products.Lat.isRegular_power _ reg) (t k) (RamanujanBound.GrMod.homMk (fun a => ModuleCat.ofHom (.piMap fun _ => (f.app a).hom))
      fun a b x _ => ModuleCat.hom_ext (LinearMap.ext fun v => funext fun j => congr($(f.comm a b x) (v j)))) (fun a => .piMap fun _ => onto a) (div_pos pos (pos.trans_le l)) (div_le_one_of_le₀ l n.cast_nonneg)
    exact ⟨W, Q, g, S, m k a, b, m h c, r⟩
  obtain ⟨φ, const, rank⟩ := exists_corner Y.C pos.le le
  have each {M : Y.Mod H} (h : IsTaut M) : ∃ (n : _) (R : Matrices Y.all Y.C n) (ι : _), R.IsMatrixModel M ι ∧ IsPlain (R.map φ).module ∧ IsMultiple w M (spread (R.map φ).module) := by
    obtain ⟨n, R, ι, of, even⟩ := exists_even (h.isOver · |>.finite)
    have p : IsPlain (R.map φ).module := ⟨inferInstance, fun a => isOver_module fun c => by rw [Matrices.map_act, even a (h.isOver a)]; exact Matrix.ext fun _ _ => const ..⟩
    exact ⟨n, R, ι, of, p, fun _ _ _ _ a b x => by rw [isMultiple_spread p, one_mul, (R.map φ).of_module.rank, of.rank]; exact rank (R.blocks a b x)⟩
  obtain ⟨⟨n, R, i, x, p, m⟩, n', R', i', y, q, m'⟩ := And.intro (each h) (each k)
  choose A right val using fun a => (x.shows a).exists_matrix (i' a ∘ₗ (f.app a).hom)
  have comm {a b : Deg H} {s} (mem : s ∈ Y.all.sec ↑(b - a)) v : (A b).map φ *ᵥ ((R.map φ).act a b s *ᵥ v) = (R'.map φ).act a b s *ᵥ ((A a).map φ *ᵥ v) := by
    have := (x.shows a).ext (A := A b * R.act a b s) (B := R'.act a b s * A a) fun v => by
      simp only [← mulVec_mulVec, x.comm mem, val, LinearMap.comp_apply, y.comm mem]; exact congr(i' b ($(f.comm a b _) v))
    rw [Matrix.mul_assoc, Matrix.mul_assoc, right, R.mul_one mem] at this
    simp only [mulVec_mulVec, Matrices.map_act, ← Matrix.map_mul, this]
  let g : (R.map φ).module ⟶ (R'.map φ).module := RamanujanBound.GrMod.homMk (fun a => ModuleCat.ofHom ((Mx.lin ((A a).map φ)).restrict
    (by rintro _ ⟨v, rfl⟩; exact ⟨_, (comm (Y.all.one_mem_sub a) v).symm⟩))) fun a b z deg => by
      obtain ⟨s, mem, rfl⟩ := FormsAsCovers.Tests.Filtration.exists_of deg
      exact ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext ((congrArg ((A b).map φ *ᵥ ·) ((R.map φ).of_module.comm mem v)).symm.trans
        ((comm mem _).trans ((R'.map φ).of_module.comm mem ⟨_, _⟩))))
  refine ⟨_, _, (⟨fun a => (ModuleCat.restrictScalars _).map (g.app a), fun a b x => ModuleCat.hom_ext (LinearMap.ext fun v => by
    obtain ⟨s, mem, e⟩ := Model.exists_part a b x
    rw [e, e]; exact (congrArg (g.app b) (unspread_mul _ mem v)).trans (.trans congr($(g.comm a b _) v) (unspread_mul (R'.map φ).module mem (g.app a v)).symm))⟩ : Model.Over.spread (R.map φ).module ⟶ Model.Over.spread (R'.map φ).module),
    odd q, m', k.of_reach q.spread m'.reach, m, h.of_reach p.spread m.reach, fun _ => ?_, fun a => ?_⟩
  · have := p.spread.space
    exact good_of_fault fun g c => by rw [m.fault, (isExactAt_of_good H.2 reg c).fault (h.isOver · |>.finite), mul_zero]
  change Function.Surjective (g.app a)
  have := k.space a
  obtain ⟨s, e⟩ := Module.projective_lifting_property (f.app a).hom .id (onto a)
  obtain ⟨B, -, back⟩ := (y.shows a).exists_matrix (i a ∘ₗ s)
  have := (y.shows a).ext (A := A a * R.act a a 1 * B) (B := 1) fun v => by simp [right, ← mulVec_mulVec, back, val, show f.app a (s v) = v from congr($e v)]
  rintro ⟨_, v, rfl⟩
  refine ⟨⟨_, (B * R'.act a a 1).map φ *ᵥ v, rfl⟩, Subtype.ext (show (A a).map φ *ᵥ ((R.map φ).act a a 1 *ᵥ _) = (R'.map φ).act a a 1 *ᵥ v from ?_)⟩
  simp only [mulVec_mulVec, Matrices.map_act, ← Matrix.map_mul, ← Matrix.mul_assoc, this, Matrix.one_mul]

open Yoneda Topology in
theorem Face.exists_isThick_rk_eq_rank {F : Type} [OpField F] [Consts Y.C F] [Serves Y.C F] [NeZero d] {E : Yoneda.Exchange Y.C F} {T : NearSectionPair H E} {B : Ground} {A : B.Tame tripleUltrafilter} {Z : Sites T A} {U : GradedSubmodules M}
    {W : Y.Mod H} (q : Face o U Z) (pencils : T.HasPencils) (c : Cvx (o - T.deg 1).1) (taut : IsTaut W) (reg : IsRegular W) (g : W ⟶ M) (onto : ∀ a, Function.Surjective (g.app a))
    [HasLengths M] : ∃ (r : Face o (⊥ : GradedSubmodules W) Z) (π : r.inner.Map q.inner), IsRegular r.Q ∧ r.inner.IsThick ∧
      ∀ a : Deg H, Cvx a.1 → Mx.rk (π.app a) = rank q.inner a a := by
  have gen {a : Deg H} (k : Cvx a.1) : T.Generates (taut.flat q.big) (a + o) := pencils.of_taut (v := 1) q.big taut (isFed reg) _ one_pos one_pos (convex_add k c)
  have R (a : Deg H) (k : Cvx a.1) := (Z.nonempty_row (gen k) ((gen k).nonempty_limit _).some).some
  have : HasLengths W := (⟨taut.isOver · |>.finite⟩)
  have cv : Cvx o.1 := convex_add c (T.isConvex (v := 1) zero_le_one)
  obtain ⟨π, lim⟩ := Sites.exists_map q.big taut q.taut (g ≫ q.π) R q.R
  refine ⟨⟨q.big, q.clears, q.standard, W, taut, 𝟙 _, fun _ => Function.surjective_id, fun _ => rfl, _, _, R, fun _ => rfl⟩, π, reg,
    Ends.IsTied.isThick (N := ⊥) (k := 1) (E := {0}) taut reg (fun a b _ _ l => by specialize l 0 rfl; rw [add_zero, add_zero] at l; simpa using le_self_add.trans l) rfl (by simp)
      pencils q.big c (by simpa) one_pos taut (fun a => (Split.dim_top_quot_eq_row (⊥ : GradedSubmodules W) a).symm.trans (one_mul _).symm) R,
    fun a k => tendsto_nhds_unique (lim a k) ((q.tendsto_bar k k le_rfl).congr fun i => ?_)⟩
  rw [← q.reach_eq, reach_one, (LinearMap.range_eq_top (f := ((g ≫ q.π).app _).hom)).2 ((q.onto _).comp (onto _))]; rfl

end FormsAsCovers.Summit.Prime.Interior
