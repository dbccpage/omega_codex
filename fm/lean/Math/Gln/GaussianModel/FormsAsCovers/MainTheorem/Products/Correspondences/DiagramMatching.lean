import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Correspondences.RowDiagrams
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Correspondences.DiagramLimits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.CompanionConstants

noncomputable section

namespace FormsAsCovers.Summit.Products.Roofs

open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Matrix RamanujanBound Grand.Variety Transport.Seeds
open Transport (Ultra combs combs_le)
open Tests.Filtration (of_add of_mem value_of)
open Grand.Limit (Divisors IsConvex)
open Rate.Seed (dim dim_mono dim_map_le)
open Model.Over (mul)
open Model (Matrices)

variable {P T ι κ : Type} [Divisors P] [Fintype κ] {d n₀ I C J ℓ : ℕ} {X : Summit.Model P d} {Y₀ Y : X.Over} {H : (convex P).Convex} {M₀ : Y₀.Mod H} {n : Deg H → ℕ}
  {R : Matrices Y.all Y.C n} {𝒱 : Ultrafilter T} {m ω ε η θ : ℝ} (off : ∀ a b s i j, Lies roomᶜ (R.act a b s i j)) (odd : ∀ a, IsOdd R a) (base : ℕ → Deg H)
  (deg : ℕ × ℕ →+ Deg H) (pos : ∀ q, 0 ≤ (deg q).1)

@[reducible] def blocks : Family (Lim Y) Y.C where
  sec δ := (Y.all.sec (deg δ.2)).comap (Pi.constAddMonoidHom ..)
  one_mem δ := Y.all.one (pos δ.2)
  mul_mem p q := sec_mul (Y := Y) q p (by simp [add_comm])
  T := .range TestsBoundedBy.odd \ room
  subset := Set.sdiff_subset
  n q := n (base q.1 + deg q.2)
  act q r s := if q.1 = r.1 then R.act _ _ fun _ => s else 0
  add := by
    rintro q δ r s t e u v
    split_ifs with k; swap; exact (add_zero 0).symm
    have : deg δ.2 = base r.1 + deg r.2 - (base q.1 + deg q.2) := by rw [← k, ← e]; simp
    exact R.add (sec_congr u this) (sec_congr v this)
  mul := by
    rintro q δ r ε p s t e e' u v
    have a : q.1 ≤ r.1 := e ▸ Nat.le_add_right ..
    have b : r.1 ≤ p.1 := e' ▸ Nat.le_add_right ..
    split_ifs with k l <;> try first | omega | simp only [Matrix.zero_mul, Matrix.mul_zero]
    exact R.mul (sec_congr u (by rw [← l, ← e]; simp)) (sec_congr v (by rw [← k, ← e']; simp))
  lies := by
    rintro q δ r s S e u o i j
    split_ifs with k
    exacts [(((odd _).lies (odd _) (sec_congr u (by rw [← k, ← e]; simp)) o i j).inter (off ..)).mono (by grind), (lying _ _).zero_mem]

theorem len_blocks (q) : (blocks off odd base deg pos).len q = Model.dim R.module (base q.1 + deg q.2) := by
  rw [← Model.reach_one, R.of_module.reach (Y.all.one_mem_sub _)]; exact congrArg Mx.rk (ite_eq_left rfl)

theorem isThin_blocks {top : Idx} (c : IsConvex (deg (4, J)).1) (size : ∀ q ≤ top, Model.dim R.module (base q.1 + deg q.2) ≤ m)
    (thin : ∀ i ≤ top.1, ∀ q δ, q + δ ≤ top.2 → ∀ s ∈ Y.all.sec (deg δ), IsUnit s → Model.Over.loss R.module (base i + deg q) (base i + deg (q + δ)) s ≤ ω) :
    (blocks off odd base deg pos).IsThin (wild Y) top J m ω := by
  have h i (l : i ≤ top.1) := isThin_family (a := base i) (top := top) (J := J) off (deg.comp (.snd ..)) (pos ·.2) (fun _ _ => odd _) c (fun q k => size (i, q.2) ⟨l, k.2⟩)
    fun q δ k _ => thin i l q.2 δ.2 k.2
  refine ⟨fun q l => (len_blocks ..).trans_le (size q l), ?_, fun {q} l κ _ s w mem u => ?_⟩
  · rintro ⟨i, q⟩ ⟨i', r⟩ u v (rfl : i = i')
    simpa only [Family.len, v, u.trans v, ite_true] using! (h i v.1).near u v rfl
  · simpa only [Family.len, l, le_self_add.trans l, ite_true, eq_true (show q.1 = (q + (0, 4, J)).1 from rfl)] using! (h q.1 l.1).steady l s w mem u

variable (L : Ultra n₀ 𝒱 M₀ R.module) (away : ∀ a b u i j, Lies roomᶜ (R.of_module.mat (L.lim a b u) i j))

def join {t i i'} (g : Shifted M₀ t) (e : base i + t = base i') : Join (blocks off odd base deg pos) i i' :=
  let G a b := R.of_module.mat (L.lim a b fun _ => ModuleCat.ofHom (g.app a b))
  have comm {q r s} (m : s ∈ Y.all.sec ↑(deg r - deg q)) :
      G (base i + deg r) (base i' + deg r) * R.act (base i + deg q) (base i + deg r) s = R.act (base i' + deg q) (base i' + deg r) s * G (base i + deg q) (base i' + deg q) := by
    rw [← R.of_module.mat_act (sec_congr m), ← R.of_module.mat_act (sec_congr m), ← R.of_module.mat_comp, ← R.of_module.mat_comp]
    exact congrArg _ (ModuleCat.hom_ext (LinearMap.ext (shifted_mul (shifted L g) (by rw [← e]; abel) (by rw [← e]; abel) s)))
  { P _ _ := G _ _
    lies b x y := by
      refine ((lies_of_commute Set.countable_empty ((UltraPower.mk_surjective late).forall.2 fun c _ => ?_)).inter (away _ _ _ x y)).mono (by simp [Set.sdiff_eq])
      have := comm (q := b) (r := b) (Model.Over.const_mem_sub c _)
      rw [(odd (base i' + _)).1, ← one_mul (Y.const c), (odd _).mul_const (Y.all.one_mem_sub _), Matrix.smul_mul, R.of_module.one_mat] at this
      refine .trans ?_ (congrFun₂ this x y)
      conv_lhs => rw [← R.of_module.mat_one]
      simp only [mul_apply, Finset.sum_mul, mul_assoc]; rfl
    right b := by simp only [ite_true]; exact R.of_module.mat_one _
    comm m := by simp only [ite_true]; exact comm (sec_congr m (by simp)) }

include off odd pos away in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem nonempty_matched (D : Diagram ι κ M₀) {node : ι → ℕ} (few : ∀ i, node i ≤ I) (eq : ∀ j, base (node (D.src j)) + D.t j = base (node (D.tgt j))) (two : 2 ≤ J)
    (m0 : 0 < m) (η0 : 0 < η) (small : η ≤ 1 / 4) (εη : 2 * ε ≤ η) (θε : 2 * θ ≤ ε * η) (wide : 10 ≤ θ * C) (many : Fintype.card κ ≤ ℓ ∧ Fintype.card κ * (1 / ℓ) ≤ η)
    (convex : IsConvex (deg (4, J)).1) (size : ∀ q ≤ (I, C + 4, C * J + J), Model.dim R.module (base q.1 + deg q.2) ≤ m)
    (thin : ∀ i ≤ I, ∀ q δ, q + δ ≤ (C + 4, C * J + J) → ∀ s ∈ Y.all.sec (deg δ), IsUnit s → Model.Over.loss R.module (base i + deg q) (base i + deg (q + δ)) s ≤ θ * m)
    {φ : X.E n₀} (hφ : ∀ x, X.val n₀ x φ ≤ (deg (0, 1)).1 x) {B : Set Y.Ring} (good : IsMatched (deg (1, 0)).1 φ J J ℓ ε η B) :
    Nonempty (Matched L D (fun i => base (node i) + deg (C, C * J)) (fun i => base (node i) + deg (C + 1, C * J + J)) φ J (combs B) (12 * ((I + 1) * (η * m)))) := by
  obtain ⟨S, N, ξ, sec, sub, rfl, four⟩ := good
  have θ0 : 0 ≤ θ := (pos_of_mul_pos_left (lt_of_lt_of_le (by simp) wide) C.cast_nonneg).le
  have fits : (blocks off odd base deg pos).Fits S (UltraPower.diag late) fun _ : Fin 0 → ℕ => 1 :=
    { sec k s m := sec_congr (Y := Y) (a := k • deg (1, 0)) (sec k s m) (by rw [← map_nsmul]; simp)
      mem := ξ ▸ scalar_mem Y hφ
      lies := ξ ▸ .of_fixed fun g => (map_smul (UltraPower.diag late) g _).symm.trans (congrArg _ ((Y.variety n₀).smul_x g φ))
      const q c := by simp only [ite_true]; exact (odd _).1 fun _ => c
      zero := rfl
      add _ _ := (one_mul 1).symm
      mem_z _ := Family.one_mem ..
      lies_z _ := (lying _ _).one_mem }
  obtain ⟨Λ, lies, Z, A, onto, graph, into⟩ := nonempty_level (B₀ := room) fits
    (fun c => Grand.Transport.odd_large (Set.countable_of_injective_of_countable_image TestsBoundedBy.odd.injective.injOn c)) four sub εη many
    (fun j => join off odd base deg pos L away (D.g j) (eq j)) (fun _ m => ⟨Set.image_subset_range _ _ m, (·.2 m)⟩) two
    (isThin_blocks off odd base deg pos convex size thin) m0 θ0 η0 small θε (by
      have C1 : (1 : ℝ) ≤ C := Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun e => by norm_num [e] at wide)
      have := mul_le_mul_of_nonneg_right (wide.trans (le_add_of_nonneg_right θ0)) (show (0 : ℝ) ≤ C * J + 1 by positivity)
      push_cast; nlinarith [J.cast_nonneg (α := ℝ)]) (fun _ => few _) fun _ => few _
  suffices Nonempty (Matched L D (fun i => base (0 + node i) + deg (C, C * J)) (fun i => base (0 + node i) + deg (C + 1, C * J + J)) φ J
    (combs ((fun s _ => s) '' N)) (12 * ((I + 1) * (η * m)))) by simpa only [Nat.zero_add] using this
  simp only [len_blocks, ite_true, fun i => eq_true (show ((0, C, C * J) + (i, 0, 0)).1 = ((0, C, C * J) + (i, 1, J)).1 from rfl)] at onto graph into
  have com {a b} {u : R.module.obj a ⟶ R.module.obj b} (o : ∀ i j, Lies roomᶜ (R.of_module.mat u i j)) (c) :
      ModuleCat.ofHom (scale off a ⟨_, lies c⟩) ≫ u = u ≫ ModuleCat.ofHom (scale off b ⟨_, lies c⟩) := by
    ext v : 3
    exact (R.of_module.mat_apply u _).symm.trans ((mulVec_left (fun i j => (o i j).apart (lies c) disjoint_compl_left) v.1).trans (congrArg _ (R.of_module.mat_apply u v)))
  let p : Means J L := ⟨fun c => GrMod.homMk (fun b => ModuleCat.ofHom (scale off b ⟨_, lies c⟩)) fun b b' x m => by
      obtain ⟨s, k, rfl⟩ := Tests.Filtration.exists_of m
      exact (com (by rw [R.of_module.mat_act k]; exact off _ _ _) c).symm,
    Λ.T, Λ.disjoint, Λ.subset, fun c b => by
      have : (roots (Λ.T c)).aeval (⟨_, lies c⟩ : lying Y.C room) = 0 := Subtype.ext ((map_roots (lying Y.C room).subtype ..).symm.trans (Λ.root c))
      exact (map_roots (scale off b) ..).trans (by rw [this, map_zero]), fun c a b u => com (away _ _ _) c⟩
  refine ⟨p, fun i => (Z (node i)).map ((Mx.lin (R.act _ _ 1)).rangeRestrict.compLeft Bool), fun i => (A (node i)).comap ((Mx.img (R.act _ _ 1)).subtype.compLeft Bool),
    fun i c => sub_le_iff_le_add.2 ((onto _ (few i) c).trans (add_le_add ?_ le_rfl)), fun i => le_trans ?_ (graph _ (few i)), ?_⟩
  · refine le_trans (dim_mono ?_ le_rfl) (dim_map_le (f := Submodule.subtype _) bot_le _)
    rintro _ ⟨v, m, rfl⟩; exact ⟨_, ⟨_, ⟨v, m, rfl⟩, rfl⟩, rfl⟩
  · exact dim_le_of_injective (Subtype.val_injective.comp_left (α := Bool)) le_rfl
  rintro j s m l le _ ⟨v, h, rfl⟩
  have pow : Transport.Seeds.scalar Y (l • φ) ∈ Y.all.sec (deg (0, J)) := by
    rw [scalar_nsmul]; simpa [le, ξ] using! (blocks off odd base deg pos).mul_mem (Family.pow_mem fits.mem l) ((blocks off odd base deg pos).one_mem (0, 0, J - l))
  have mem {s} (m : s ∈ Y.all.sec (deg (1, 0))) (a) : s * Transport.Seeds.scalar Y (l • φ) ∈ Y.all.sec ↑(a + deg (C + 1, C * J + J) - (a + deg (C, C * J))) :=
    sec_mul m pow (by rw [show (C + 1, C * J + J) = (C, C * J) + (1, 0) + (0, J) from rfl, map_add, map_add]; abel)
  have all := combs_le (Y := Y) (B := (fun s _ => s) '' N) (D := deg (1, 0)) (Set.image_subset_iff.2 fun s m => fits.sec 1 (sub m))
  generalize e : (fun c => (shifted L (D.g j)).app _ _ _) = w
  let F : combs ((fun s _ => s) '' N) →+ _ := .mk' (fun s => p.ports.move _ (base (0 + node (D.tgt j)) + deg (C + 1, C * J + J)) (s * Transport.Seeds.scalar Y (l • φ)) l w)
    fun s t => funext fun c => by
      simp only [SeparatedConstantPair.move, mul, AddSubgroup.coe_add, add_mul, of_add (mem (all s.2) _) (mem (all t.2) _), map_add (R.module.act _ _), ModuleCat.hom_add,
        LinearMap.add_comp, LinearMap.comp_add]; rfl
  change F ⟨s, m⟩ ∈ _
  induction m using AddSubgroup.closure_induction with
  | zero => exact F.map_zero ▸ zero_mem _
  | add s t a b p q => exact F.map_add ⟨s, a⟩ ⟨t, b⟩ ▸ add_mem p q
  | neg s a p => exact F.map_neg ⟨s, a⟩ ▸ neg_mem p
  | mem _ m =>
    obtain ⟨_, ⟨s, m, rfl⟩, c, rfl⟩ := m
    subst e
    refine Eq.subst (motive := (· ∈ A _)) (funext fun i => ?_) (into j s m l le (UltraPower.mk late c) v h)
    have k := mem (s := fun _ => s) (fits.sec 1 (sub m)) (base (0 + node (D.tgt j)))
    change _ = ((scale off _ ⟨_, lies i⟩ ^ l) (mul R.module _ _ ((fun _ => s) * Y.const c * _) _)).1
    rw [← map_pow, ← (commute_scalar Y _ (Y.const c)).right_comm, mul, GrMod.mk'_act (of_mem ..)]
    change _ = Λ.Λ i ^ l • (R.act _ _ (Y.all.value _) *ᵥ Submodule.subtype _ (L.lim _ _ _ _))
    erw [value_of (Y.all.mul_mem_sub (Model.Over.const_mem_sub c _) k), (odd _).mul_const k, ← R.of_module.mat_apply]
    change _ = _ • (_ *ᵥ _ *ᵥ R.act _ _ 1 *ᵥ v i)
    rw [mulVec_mulVec (v i), R.of_module.mat_one, scalar_nsmul, ξ]
    have swap {α β : Type} [Fintype α] (P : Matrix β α Y.C) (c : Y.C) x : P *ᵥ c • x = (MulOpposite.op c • P) *ᵥ x := by ext; simp [mulVec, dotProduct, mul_assoc]
    exact congrArg _ (swap ..)

end FormsAsCovers.Summit.Products.Roofs
