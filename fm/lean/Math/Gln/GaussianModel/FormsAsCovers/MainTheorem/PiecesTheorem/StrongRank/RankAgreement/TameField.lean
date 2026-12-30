import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.DisjointSites

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand RamanujanBound Generic Matrix Filter Tests.Filtration
open FormsAsCovers.Summit.Strong.Defect (twists slots home)
open Grand.Limit (Divisors)
local notation "Cvx" => Grand.Limit.IsConvex
variable {K₀ K₁ P ι : Type} [OpField K₀] [OpField K₁] [Fintype ι] [DecidableEq ι] {𝓡 𝓣 : Subring K₀} [Divisors P] {d k : ℕ} {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex}
  {n : Deg H → ℕ} {a b : Deg H} {S : Acts 𝓡 𝕐 n} {M : GrMod (𝕐.all.deg H) (ModuleCat.{0} K₀ᵐᵒᵖ)} {W : GrMod (𝕐.all.deg H) (ModuleCat.{0} K₁ᵐᵒᵖ)} {u : ι → Deg H} {e : K₁ →+* K₀}

theorem exists_projection (U : Submodule K₀ᵐᵒᵖ (Fin k → K₀)) : ∃ E : Matrix (Fin k) (Fin k) K₀, E * E = E ∧ Mx.img E = Rk.closure U := by
  obtain ⟨M, e⟩ := Mx.exists_eq_img (X := Rk.closure U) (saturated_iff_fg.1 (Rk.closed_closure U))
  obtain ⟨G, k, -⟩ := Mx.regular M
  rw [e]; exact ⟨M * G, by rw [← _root_.mul_assoc, k], le_antisymm (by rintro _ ⟨v, rfl⟩; exact ⟨G *ᵥ v, by simp⟩) (by rintro _ ⟨v, rfl⟩; exact ⟨M *ᵥ v, by simp [k]⟩)⟩

theorem splits_top : Splits (⊤ : Subring K₁) := fun U => by
  obtain ⟨E, i, e⟩ := exists_projection U
  exact ⟨E.map (⟨·, trivial⟩), Matrix.map_injective (Subring.subtype_injective ⊤) (Matrix.map_mul.trans i), e⟩

theorem Sim.trans {E F G : Matrix (Fin k) (Fin k) K₀} (x : Sim E F) (y : Sim F G) : Sim E G := ⟨by rw [← y.1, ← _root_.mul_assoc, x.1], by rw [← x.2, ← _root_.mul_assoc, y.2]⟩

theorem IsPole.sum {y} (h : IsPole S y) (cv : ∀ j, Cvx (u j).1) :
    IsPole (S.sum u) y := ⟨h.1, fun a p => by
  choose W k using fun j => add_right_comm a (u j) y.g ▸ @h.2 (a + u j) (p.add (cv j))
  exact ⟨(blockDiagonal' W).submatrix (label _) (label _), by simp only [Acts.sum, submatrix_mul_equiv, ← blockDiagonal'_mul, k]⟩⟩

variable (splits : Splits 𝓡) (J : Chart S 𝓡.subtype M)

theorem Chart.sim {X : Generic.Part M} (p : Cvx a.1) {E : Matrix (Fin (n a)) (Fin (n a)) K₀} (i : E * E = E) (full : ∀ v, E *ᵥ v ∈ (J.ι p).range)
    (row : ∀ v, v ∈ X.row a ↔ E *ᵥ J.ι p v = J.ι p v) : Sim E ((J.proj splits X p).map 𝓡.subtype) := by
  obtain ⟨idem, img⟩ := J.proj_spec splits X p
  constructor <;> refine ext_iff_mulVec.2 fun v => ?_ <;> rw [← mulVec_mulVec]
  · have := (saturated_bot.comap (Mx.lin (1 - E))) (le_zero_iff.1 ((Rk.anti_right (Submodule.map_le_iff_le_comap.2 fun v m => by
      simp [sub_mulVec, (row v).1 m])).trans (Rk.closure_self ((X.row a).map (J.ι p))).le)) (img.le ⟨v, rfl⟩)
    exact .symm (by simpa [-mulVec_mulVec, sub_mulVec, sub_eq_zero] using this)
  obtain ⟨w, k⟩ := full v
  obtain ⟨z, l⟩ := img.ge (Rk.le_closure _ ⟨w, (row w).2 (by rw [k, mulVec_mulVec, i]), k⟩)
  rw [← l]; exact (mulVec_mulVec z _ ((J.proj splits X p).map 𝓡.subtype)).trans (by rw [← Matrix.map_mul, idem]; rfl)

theorem Rep.mem_plain {ψ : 𝓡 →+* K₁} {x y} {E : Matrix (Fin k) (Fin k) 𝓡} {v} : v ∈ (Rep.mk ψ ⊥ ⊤ x y).fixed E ↔ E.map ψ *ᵥ v = v := by
  rw [eq_comm]; simp [Rep.fixed, power, Matrix.map_sub, sub_mulVec, sub_eq_zero]

variable {J} in
theorem Fresh.isTame (φ : Fresh S) (full : J.IsFull) (keeps : ∀ x ∈ 𝓣, φ.e x ∈ 𝓣) {X} (h : J.IsTame splits 𝓣 X) : J.IsTame splits 𝓣 (φ.part splits J X) := fun a p => by
  obtain ⟨E, x, y⟩ := h p
  have one := congrArg (Matrix.map · φ.hom) (J.one_proj splits X p)
  beta_reduce at one; rw [Matrix.map_mul, φ.fixes p p (𝕐.all.one_mem_sub a) (one_mem _)] at one
  exact ⟨E.map (φ.e.restrict 𝓣 𝓣 keeps), .trans (F := ((J.proj splits X p).map φ.hom).map 𝓡.subtype)
    ⟨(Matrix.map_mul (f := φ.e)).symm.trans (congrArg (Matrix.map · φ.e) x), (Matrix.map_mul (f := φ.e)).symm.trans (congrArg (Matrix.map · φ.e) y)⟩
    (J.sim splits p (by rw [← Matrix.map_mul, φ.idem]) (fun v => by rw [one, Matrix.map_mul, ← mulVec_mulVec]; exact full p _) fun v => by rw [φ.row_part splits J p]; exact Rep.mem_plain)⟩

variable (S W e) in
structure Base where
  T : Acts (⊤ : Subring K₁) 𝕐 n
  I : Chart T (Subring.subtype ⊤) W
  eq {a b : Deg H} {s} : Cvx a.1 → Cvx b.1 → s ∈ 𝕐.all.sec ↑(b - a) → (T a b s).map (e.comp (Subring.subtype ⊤)) = (S a b s).map 𝓡.subtype

variable (e) in
abbrev Rep.along : Rep K₀ (⊤ : Subring K₁) := ⟨e.comp (Subring.subtype ⊤), ⊥, ⊤, bot_le, by simp +contextual⟩

namespace Base
variable (β : Base S W e) {X Y : Generic.Part W}

def chart : Chart β.T (Rep.along e).ψ M := ⟨J.ι, J.inj, fun p q _ m v => (J.comm p q m v).trans (congrArg (· *ᵥ _) (β.eq p q (value_mem m)).symm)⟩

def up (X : Generic.Part W) : Generic.Part M := β.I.special splits_top (.along e) (β.chart J) X

theorem mem_up (p : Cvx a.1) (v) : v ∈ (β.up J X).row a ↔ (β.I.proj splits_top X p).map (Rep.along e).ψ *ᵥ J.ι p v = J.ι p v := by
  rw [up, β.I.row_special _ _ _ p]; exact Rep.mem_plain

def sum (cv : ∀ j, Cvx (u j).1) : Base (S.sum u) (twists W u) e := ⟨_, β.I.sum cv, fun {a b _} p q m => by
  rw [Acts.map_sum, Acts.map_sum]; exact congrArg diagOf (funext fun k => β.eq (a := a + u k) (b := b + u k) (p.add (cv k)) (q.add (cv k)) (Model.Over.mem_shift m _))⟩

include β in
theorem acts : S.IsTame e.range := fun _ _ _ p q m i j => ⟨_, congrFun₂ (β.eq p q m) i j⟩

theorem isSteady {κ : Robustness.Ranks.Kind (𝕐.all.deg H)} (pole : ∀ y ∈ κ.unit, IsPole β.T y) (x : X.IsSteady (𝕐.all.rich H) κ)
    (top : (⊤ : Generic.Part M).IsSteady (𝕐.all.rich H) κ) : (β.up J X).IsSteady (𝕐.all.rich H) κ := fun y i a (p : Cvx a.1) => by
  have mem : y.x ∈ 𝕐.all.deg H (a + y.g - a) := by rw [add_sub_cancel_left]; exact y.mem
  refine (Submodule.map_le_iff_le_comap.2 ((β.up J X).keeps mem)).antisymm fun v k => ?_
  obtain ⟨⟨v, -, rfl⟩, W, e⟩ := And.intro ((top i p).ge (x := v) trivial) ((pole y i).2 p)
  exact ⟨v, β.I.mem_special _ _ _ p (p.add (pole y i).1) mem e (x i p).ge k, rfl⟩

variable {J} (full : J.IsFull)

section
include full

theorem isFull : (β.chart J).IsFull := fun p v => by rw [β.eq p p (𝕐.all.one_mem_sub _)]; exact full p v

theorem isTame : J.IsTame splits e.range (β.up J X) := fun _ p => ⟨(β.I.proj splits_top X p).map (e.rangeRestrict ·.1),
  J.sim splits p (E := (β.I.proj splits_top X p).map (Rep.along e).ψ) (by rw [← Matrix.map_mul, (β.I.proj_spec _ X p).1])
    (fun v => by rw [β.I.one_proj, Matrix.map_mul, ← mulVec_mulVec]; exact β.isFull full p _) (β.mem_up J p)⟩

theorem same : (∀ {a : Deg H}, Cvx a.1 → ParametrisedFamilies.gauge K₀ᵐᵒᵖ ((β.up J Y).row a) ((β.up J X).row a) = ParametrisedFamilies.gauge K₁ᵐᵒᵖ (Y.row a) (X.row a)) ∧
    ∀ {𝔹 : Axes (𝕐.all.deg H) d} {a}, Cvx 𝔹.h.1 → Cvx (a - 𝔹.h).1 → koszul 𝔹 ((β.up J Y).mod (β.up J X)) a = koszul 𝔹 (Y.mod X) a := by
  let F : Fibre (K := fun _ => K₀) ⊤ β.T atTop (fun _ => M) 1 := ⟨fun _ => .along e, fun _ => β.chart J, fun _ => β.isFull full, fun _ _ _ _ _ _ _ _ => trivial,
    fun T _ => tendsto_const_nhds_iff.2 <| by
      simp only [Rep.rank, power, Submodule.pi_top, Submodule.pi_univ_bot, Submodule.map_top, ENNReal.coe_one, _root_.one_mul]
      exact (Mx.Rk_img _).trans ((congrArg _ (Weak.Action.rk_map e (T.map (Subring.subtype ⊤)))).trans (Mx.Rk_img _).symm)⟩
  have tame (X) : β.I.IsTame splits_top ⊤ X := fun _ p => ⟨β.I.proj splits_top X p, and_self_iff.2 (by rw [← Matrix.map_mul, (β.I.proj_spec _ X p).1])⟩
  exact ⟨fun p => by rw [gauge_eq, gauge_eq]; exact (tendsto_const_nhds_iff.1 (F.tendsto_gap splits_top β.I Y X ⟨tame Y, tame X⟩ p)).trans (_root_.one_mul _),
    fun p q => (tendsto_const_nhds_iff.1 (F.tendsto_koszul splits_top β.I Y X ⟨tame Y, tame X⟩ p q)).trans (_root_.one_mul _)⟩

end

omit full in
theorem row_up_groundPart {h : Deg H} {j k} (cv : ∀ i, Cvx (slots h j k i).1) (p : Cvx a.1) : ((β.sum cv).up (J.sum cv) (home h j k X)).row a = (home h j k (β.up J X)).row a := by
  have maps {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → Deg H} (cv : ∀ j, Cvx (u j).1) (o) :
      Chart.Match (a := a + u o) β.I (β.I.sum cv) (.along e) (β.chart J) ((β.sum cv).chart (J.sum cv)) (p.add (cv o)) p
        ((Summit.Strong.Defect.single W u o).app a) ((Summit.Strong.Defect.single M u o).app a) ∧
      Chart.Match (b := a + u o) (β.I.sum cv) β.I (.along e) ((β.sum cv).chart (J.sum cv)) (β.chart J) p (p.add (cv o)) (ModuleCat.ofHom (.proj o)) (ModuleCat.ofHom (.proj o)) := by
    have key {K : Type} [OpField K] {𝓡 : Subring K} {S : Acts 𝓡 𝕐 n} {M} (J : Chart S 𝓡.subtype M) (ψ : (⊤ : Subring K₁) →+* K) :
        (∀ v, (J.sum cv).ι p (((Summit.Strong.Defect.single M u o).app a).hom v) =
          (submatrix 1 id fun r => (label fun j => n (a + u j)).symm ⟨o, r⟩).map ψ *ᵥ J.ι (a := a + u o) (p.add (cv o)) v) ∧
        ∀ v : (twists M u).obj a, J.ι (a := a + u o) (p.add (cv o)) (v o) = (submatrix 1 (fun r => (label fun j => n (a + u j)).symm ⟨o, r⟩) id).map ψ *ᵥ (J.sum cv).ι p v := by
      simp only [← submatrix_map, Matrix.map_one _ ψ.map_zero ψ.map_one]
      refine ⟨fun v => funext ((label fun j => n (a + u j)).symm.surjective.forall.2 fun ⟨i, r⟩ => ?_), fun v => funext fun r => ?_⟩
      on_goal 1 => obtain rfl | ne := eq_or_ne i o
      all_goals simp [-Equiv.symm_symm, Chart.sum, flatten_apply, Summit.Strong.Defect.single, mulVec, dotProduct, one_apply, *]
    exact ⟨⟨_, (key β.I _).1, (key J _).1⟩, _, (key β.I _).2, (key J _).2⟩
  refine le_antisymm (fun v m => ⟨v (0, true, 0), (maps cv (0, true, 0)).2.keeps splits_top (Y := X) (by
    rintro _ ⟨w, i, rfl⟩; simpa [Summit.Strong.Defect.single] using i) m, funext fun i => ?_⟩)
      (Submodule.map_le_iff_le_comap.2 ((maps cv (0, true, 0)).1.keeps splits_top (X := X) (Y := home h j k X) (Submodule.le_comap_map ..)))
  obtain rfl | ne := eq_or_ne i (0, true, 0); simp [Summit.Strong.Defect.single]
  have q : Cvx (a + slots h j k i).1 := p.add (cv i)
  have := (β.mem_up J (X := ⊥) q (v i)).1 ((maps cv i).2.keeps splits_top (Y := ⊥) (by rintro _ ⟨w, -, rfl⟩; simp [Summit.Strong.Defect.single, ne]) m)
  rw [← _root_.one_mul (β.I.proj _ ⊥ q), (β.I.mul_proj (X := ⊥) _ q).2 fun v m => by simp [show v = 0 from m]] at this
  exact J.inj q (.trans (by simp [Summit.Strong.Defect.single, ne]) this)

end FormsAsCovers.Summit.Prime.Strong.Base
