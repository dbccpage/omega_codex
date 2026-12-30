import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.GenericSolutions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Main

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Yoneda.Sites
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Model Model.Over Matrix
open Grand.Limit (Divisors)
open FormsAsCovers.Summit.Products (xs relLength_nonneg relLength_eq_zero_of_le relLength_mono₂ relLength_sup_le₂ relLength_triangle₂ relLength_map_le₂)
open Plane (Covers)

local notation "Cv" => Grand.Limit.IsConvex

variable {F Ω Ω' P C ρ α β γ : Type} [OpField F] [OpField Ω] [OpField Ω'] [OpField C] [Divisors P] [Fintype ρ] [DecidableEq ρ] [Fintype α] [Fintype β] [Fintype γ] {d : ℕ} {X : Model P d}
  {Y : X.Over} {H : (convex P).Convex} {B : Ground} {A : B.Tame tripleUltrafilter} {deg : ρ → Deg H} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {N : Sites T A} {M : Y.Mod H}
  {L : Flat fun _ => M} {a b o : Deg H} {k : Deg H → ℕ} {R : ∀ a : Deg H, Limit.IsConvex a.1 → N.Row L (a + o) (k a)} (G : (inner R).Folding deg)

local notation "𝕌" => UltraPower B.E tripleUltrafilter

theorem img_eq_iSup {α : Type} (x : Matrix α β C) : Mx.img x = ⨆ c, Cᵐᵒᵖ ∙ (x · c) := by
  classical
  refine le_antisymm ?_ (iSup_le fun c => (Submodule.span_singleton_le_iff_mem ..).2 ⟨Pi.single c 1, by ext; simp⟩)
  rintro _ ⟨v, rfl⟩
  rw [show Mx.lin x v = ∑ c, MulOpposite.op (v c) • (x · c) from funext fun r => by simp [mulVec, dotProduct]]
  exact sum_mem fun c _ => Submodule.mem_iSup_of_mem c (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

theorem exists_part {V ι : Type} [AddCommGroup V] [Module Cᵐᵒᵖ V] [Module.Finite Cᵐᵒᵖ V] (Z : ι → Submodule Cᵐᵒᵖ V) {ε} (p : 0 < ε) : ∃ s : Finset ι, xs (⨆ i, Z i) (⨆ i : s, Z i) ≤ ε :=
  (exists_finite Z (sub_lt_self _ p)).imp fun s lt => (mass_sub (iSup_le fun i : s => le_iSup Z i)).ge.trans (sub_le_comm.1 lt.le)

variable (R) in
def toFrame (p : Cv a.1) : Matrix (Fin (k a)) (Fin (k a)) 𝕌 := ((R a p).V.map (emb (Up Y.C) (Up F))).map N.Φ

variable (R) in
abbrev frameMat {s} (m : Joins a b s) := NearSectionPair.mat (R a m.1).1.1 (R b m.2).1.1 ((m.isFree T o).maps M)

theorem toFrame_act {s} (m : Joins a b s) (w : Fin (k a) → Op A.L) :
    toFrame R m.2 *ᵥ (A.ι ∘ ((inner R).act a b s *ᵥ w)) = (frameMat R m).map N.Φ *ᵥ toFrame R m.1 *ᵥ (A.ι ∘ w) := by
  rw [show A.ι ∘ ((inner R).act a b s *ᵥ w) = ((R a m.1).mat (R b m.2) s).map N.Φ *ᵥ (A.ι ∘ w) from ι_act R m ▸ funext (RingHom.map_mulVec A.ι.toRingHom _ w)]
  simp only [mulVec_mulVec, toFrame, ← Matrix.map_mul, Row.mat, NearSectionPair.sec_eq _ _ (m.isFree T o), ← Matrix.mul_assoc, Row.inv]
  rw [NearSectionPair.one_mat]

def slice (r : ρ) (y : Op A.L) (i : Fin (k (deg r))) : Op A.L := G.V ⟨r, i⟩ () * y

def point (r : ρ) : Op A.L →+ Fin (k (deg r)) → 𝕌 := .mk' (fun y => toFrame R (G.isConvex r) *ᵥ (A.ι ∘ slice G r y)) fun _ _ => by
  rw [← mulVec_add]; exact congrArg _ (funext fun _ => by simp [slice, mul_add])

abbrev line (r : ρ) (y : Op A.L) : Submodule 𝕌ᵐᵒᵖ ((Σ _ : Unit, Fin (k (deg r))) → 𝕌) := 𝕌ᵐᵒᵖ ∙ (point G r y ·.2)

theorem point_mul (r x y) {s : ρ → _} {b} (f : Matrix (Fin (k b)) (Fin (k (deg r))) (Op A.L)) (p : Cv b.1) (m : ∀ l, Joins (deg l) b (s l))
    (e : ∀ l, f * (show Matrix (Fin (k (deg r))) (Fin (k (deg l))) _ from G.tile r l x) = (inner R).act (deg l) b (s l)) :
    toFrame R p *ᵥ (A.ι ∘ (f *ᵥ slice G r (x * y))) = ∑ l, (frameMat R (m l)).map N.Φ *ᵥ point G l y := by
  have sum : slice G r (x * y) = ∑ l, G.tile r l x *ᵥ slice G l y := funext fun i => by
    conv_lhs => rw [← one_mul y, ← G.sum_tiles]
    simp only [slice, Finset.sum_apply, mulVec, dotProduct, Inner.Folding.tile, AddMonoidHom.mk'_apply, of_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [sum, mulVec_sum, show ∀ v : ρ → Fin (k b) → Op A.L, A.ι ∘ ∑ l, v l = ∑ l, A.ι ∘ v l from fun _ => funext (by simp), mulVec_sum]
  exact Finset.sum_congr rfl fun l _ => .trans (by rw [← e, ← mulVec_mulVec]) (toFrame_act (R := R) (m l) _)

include G in
theorem joins_block (s : Prime.blocks Y deg) (r l) : Joins (deg l) (deg r) (s.1 r l) := ⟨G.isConvex l, G.isConvex r, s.2 r l⟩

theorem point_fold (r s y) : point G r (G.fold s * y) = ∑ l, (frameMat R (joins_block G s r l)).map N.Φ *ᵥ point G l y := by
  simpa only [one_mulVec] using! point_mul G r (G.fold s) y 1 (G.isConvex r) (joins_block G s r) fun l => (Matrix.one_mul _).trans (G.tile_fold ..)

theorem point_one (r y) : (R _ (G.isConvex r)).one.map N.Φ *ᵥ point G r y = point G r y := by
  rw [← one_mul y, ← G.fold.map_one, point_fold, mulVec_sum]; simp only [mulVec_mulVec, ← Matrix.map_mul, NearSectionPair.one_mat]

theorem point_entry {φ : F →ₒ Ω} {Γ : Standard S φ T.reserved} {D} (e : N.Entry deg Γ D) (r y i) : point G r (e.p * y) i = N.Φ e.u * point G r y i := by
  simp only [point, AddMonoidHom.mk'_apply, mulVec, dotProduct, Finset.mul_sum, Function.comp, slice]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [(Apart.commute ⟨_, ((lies_prod.1 G.lies).2.apply ⟨r, t⟩).apply (), e.lies⟩).left_comm, map_mul, e.eq]
  exact ((Apart.commute ⟨_, (emb _ (Up F)).lies_iff.2 (Row.lies ..).2.1, (up φ).lies_iff.1 e.jets.2⟩).map N.Φ).left_comm _

theorem relLength_iSup_line_le (r) (x : α → Op A.L) (y : β → Op A.L) : xs (⨆ i, line G r (x i)) (⨆ i, line G r (y i)) ≤ xs (⨆ i, (Op A.L)ᵐᵒᵖ ∙ x i) (⨆ i, (Op A.L)ᵐᵒᵖ ∙ y i) := by
  have a {α : Type} [Fintype α] (x : α → Op A.L) : ⨆ i, line G r (x i) =
      (Mx.img ((Matrix.of fun t i => slice G r (x i) t).map A.ι.toRingHom)).map (Mx.lin ((toFrame R (G.isConvex r)).submatrix (fun p : Σ _ : Unit, Fin (k (deg r)) => p.2) id)) := by
    rw [← Plane.img_product, img_eq_iSup]; rfl
  have b {α : Type} [Fintype α] (x : α → Op A.L) : Mx.img (Matrix.of fun t i => slice G r (x i) t) = (⨆ i, (Op A.L)ᵐᵒᵖ ∙ x i).map (.pi fun t => left (G.V ⟨r, t⟩ ())) := by
    simp only [img_eq_iSup, Submodule.map_iSup, Submodule.map_span, Set.image_singleton]; rfl
  rw [a, a]; refine (relLength_map_le₂ ..).trans ?_
  rw [Plane.relLength_img_map_ringHom, b, b]; exact relLength_map_le₂ ..

omit [Serves Y.C F] in
theorem kills_left {a : ρ → Deg H} {x : β → Matrix ρ ρ Y.flat.Fn} {u v w y} (p : ∀ i, x i ∈ T.near a u) (q : y ∈ T.near a (w - (v + u))) {m : β → _} (k : ∑ i, T.on L a v (v + u) (x i) (m i) = 0) :
    ∑ i, T.on L a v w (y * x i) (m i) = 0 := by
  have e (i) := NearSectionPair.on_on (L := L) (u := v) (y := x i) (by rw [add_sub_cancel_left]; exact p i) q (m i)
  simpa only [map_sum, map_zero, e] using congrArg (T.on L a _ w y) k

omit [Serves Y.C F] in
theorem ker_grows {a : ρ → Deg H} {x : Matrix α β _} {u w} (p : ∀ i j, x i j ∈ T.near a (whole u)) (le : u ≤ w) (v) :
    (T.onAll L a v (v + whole u) x).ker ≤ (T.onAll L a v (v + whole w) x).ker := fun m k => funext fun i => (blocks_apply ..).trans <| by
  simpa only [one_mul] using! kills_left (y := 1) (w := v + whole w) (p i) (NearSectionPair.near_diagonal (Y.wide.one (T.nonneg (by simpa using whole_mono le))))
    ((blocks_apply ..).symm.trans (congrFun k i))

omit [Serves Y.C F] in
theorem kills_schur [DecidableEq γ] {a : ρ → Deg H} {z : Matrix α β (C × Matrix ρ ρ Y.flat.Fn)} {x : Matrix α γ _} {y u} (near : ∀ i j, (fromBlocks z x y 1 i j).2 ∈ T.near a (whole u)) (v) {m}
    (k : m ∈ (T.onAll L a v (v + whole u) ((fromBlocks z x y 1).map Prod.snd)).ker) : (m <| .inl ·) ∈ (T.onAll L a v (v + whole (u + u)) ((z - x * y).map Prod.snd)).ker := funext fun i => by
  have gap : v + whole (u + u) - (v + whole u) = whole u := by rw [map_add]; abel
  have row (i) {t} (q : t ∈ T.near a (whole u)) := kills_left (w := v + whole (u + u)) (near i) (gap.symm ▸ q) ((blocks_apply ..).symm.trans (congrFun k i))
  have first := row (.inl i) (t := 1) (NearSectionPair.near_diagonal (Y.wide.one (T.nonneg (whole_nonneg u))))
  have second := Finset.sum_eq_zero (s := .univ) fun g _ => row (.inr g) (near (.inl i) (.inr g))
  have one (g) : ∑ l, T.on L a v (v + whole (u + u)) ((x i g).2 * ((1 : Matrix γ γ (C × _)) g l).2) (m (.inr l)) = T.on L a v _ (x i g).2 (m (.inr g)) := by
    rw [Fintype.sum_eq_single g fun _ n => by simp [n.symm, NearSectionPair.on_zero]]; simp
  simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, one_mul, one, Finset.sum_add_distrib] at first second
  have mem (g j) : (x i g).2 * (y g j).2 ∈ T.near a (v + whole (u + u) - v) := by rw [add_sub_cancel_left, map_add]; exact NearSectionPair.near_mul (near (.inl i) (.inr g)) (near (.inr g) (.inl j))
  refine (blocks_apply ..).trans (add_right_cancel (.trans ?_ ((add_right_cancel (first.trans second.symm)).trans (zero_add _).symm)))
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa [mul_apply, Prod.snd_sum] using (NearSectionPair.on_sum (L := L) (x := fun g : Option γ => g.elim ((z i j).2 - ∑ g, (x i g).2 * (y g j).2) fun g => (x i g).2 * (y g j).2)
    (Option.rec (sub_mem (NearSectionPair.near_mono (by simpa using whole_nonneg u) (near (.inl i) (.inl j))) (sum_mem fun g _ => mem g j)) (mem · j)) (m (.inl j))).symm

variable {φ : F →ₒ Ω} {ψ : F →ₒ Ω'} (Γ : Standard S φ T.reserved) (W : Plane S ψ T.reserved) (j : C →+* Up W.E) (Φ : Up W.E →+* UltraPower B.E tripleUltrafilter)

variable (R deg) in
structure Agree : Prop where
  bounds : W.Bounds j
  clears : T.Clears
  embeds (z) : Φ (up W.j z) = N.Φ z
  mem {a b s} (m : Joins a b s) (r c) : up W.j (frameMat R m r c) ∈ j.range
  jets {D : ℕ} (e : N.Entry deg Γ D) : W.Jets (D, D) e.u e.z ∧ up W.j e.u ∈ j.range

variable (T L o) in
def output (t : β → Prime.blocks Y deg) (r : ρ) (v) : (β → T.Rows L (deg · + o) v) →ₗ[Y.flat.Cᵐᵒᵖ] Unit → L.mod.obj (deg r + o + T.deg v) :=
  .pi fun _ => .proj (φ := fun r => L.mod.obj (deg r + o + T.deg v)) r ∘ₗ ∑ i, T.on L (deg · + o) v v (T.spread (t i)) ∘ₗ .proj i

theorem spread_zero : T.spread (0 : Prime.blocks Y deg) = 0 :=
  Matrix.ext fun _ _ => (congrArg Y.seq ((exists_move_eq T.free _).choose_spec.trans (smul_zero _))).trans (map_zero _)

theorem output_eq (t : β → Prime.blocks Y deg) (r v x i) : output T L o t r v x i = ∑ i, T.on L (deg · + o) v v (T.spread (t i)) (x i) r := by
  simp only [output, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply, Finset.sum_apply]

theorem output_apply (t : β → Prime.blocks Y deg) (r v x i) : output T L o t r v x i = ∑ i, ∑ l, Free.act L _ _ (T.spread (t i) r l) (x i l) := by
  simp only [output, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply, Finset.sum_apply, NearSectionPair.on_apply]

def IsPinned (x : Matrix α β (Op A.L × Matrix ρ ρ Y.flat.Fn)) (u : ℕ × ℕ) : Prop := (∀ i j, (x i j).2 ∈ T.near (deg · + o) (whole u)) ∧
  ∀ y, x.map Prod.fst *ᵥ y = 0 → ∀ (t : β → Prime.blocks Y deg) r, W.Covers Φ (fun _ : Unit => (R _ (G.isConvex r)).1.1)
    (fun v => (T.onAll L (deg · + o) (v + 1) (v + 1 + whole u) (x.map Prod.snd)).ker.map (output T L o t r _)) (line G r (∑ i, G.fold (t i) * y i))

variable {G Γ W j Φ}

theorem _root_.FormsAsCovers.Summit.Prime.Yoneda.Plane.Covers.of_le {c : α → Deg H} {n : α → ℕ} {𝒪} {E : ∀ r, T.Frame L 𝒪 (c r) (n r)} {𝒩 𝒦 Z} (h : W.Covers Φ E 𝒩 Z) (le : ∀ v, 𝒩 v ≤ 𝒦 v) :
    W.Covers Φ E 𝒦 Z := h.mono (by simp only [relLength_eq_zero_of_le (le _), zero_div]; exact tendsto_const_nhds)

namespace Agree
variable (h : Agree deg R Γ W j Φ)
include h

variable [IsChain Y deg]

set_option maxHeartbeats 1600000 in
theorem polar {D} (Z : α → β → Polar Γ G D) : IsPinned G W Φ (.of (Z · · |>.pair)) (D + 1, D + 1) := by
  have p (i : β × ρ) := G.isConvex i.2
  have q (j : α × ρ) : Cv (deg j.2 + T.deg 1).1 := (G.isConvex j.2).add (T.isConvex zero_le_one)
  have m (j : α × ρ) (i : β × ρ) := ((Z j.1 i.1).eq j.2 i.2).1
  have pos : (0 : ℝ × ℝ) ≤ ((D : ℝ), (D : ℝ)) := whole_nonneg (D, D)
  refine ⟨fun i j r l => wideSec_mono (le_of_eq ((Submodule.coe_add ..).symm.trans (congrArg _ ?_))) (Y.wide.mul ((Z i j).near r l) (T.poly_mem pos (Z i j).e.jets.poly)), fun y null t r => ?_⟩
  · rw [show whole (D + 1, D + 1) = 1 + ((D : ℝ), (D : ℝ)) by ext <;> simp [whole_apply, add_comm], map_add]; abel
  have one (i : β × ρ) : (R _ (p i)).one = frameMat R (.one (p i)) := by
    rw [frameMat, ← NearSectionPair.sec_eq, (exists_move_eq T.free _).choose_spec]; exact ((congrArg _ (smul_one _)).trans (NearSectionPair.sec_one _)).symm
  refine ((Plane.covers_solution (Φ := Φ) (E := fun _ : Unit => (R _ (G.isConvex r)).1.1) (u := fun j i => (Z j.1 i.1).e.u) (fun i => (R _ (p i)).1) (fun j => (R _ (q j)).1.1)
    (fun j i => ((m j i).isFree T o).maps M) h.clears pos (fun j i => (h.jets (Z j.1 i.1).e).1) h.bounds (fun i => (R _ (p i)).generates)
    (fun _ i => ((joins_block G (t i.1) r i.2).isFree T o).maps M) (fun r c => by rw [Plane.genericSystem, of_apply, map_mul]; exact mul_mem (h.mem (m r.1 c.1) ..) (h.jets _).2)
    (fun i _ _ => by rw [one]; exact h.mem ..) (v := fun i => point G i.1.2 (y i.1.1) i.2) (funext fun ⟨j, c⟩ => ?_)
    fun i => by simpa only [Matrix.map_map, Function.comp_def, h.embeds] using point_one G i.2 (y i.1)).of_le fun v => ?_).anti (le_of_eq (congrArg (𝕌ᵐᵒᵖ ∙ ·) (funext fun ⟨_, c⟩ => ?_)))
  · have k (i) := congrFun (point_mul G j.2 (Z j.1 i).x ((Z j.1 i).e.p * y i) ((inner R).act _ _ 1) (q j) (fun l => m j (i, l)) fun l => ((Z j.1 i).eq j.2 l).2) c
    refine .trans (b := ∑ i, (toFrame R (q j) *ᵥ A.ι ∘ ((inner R).act (deg j.2) _ 1 *ᵥ slice G j.2 ((Z j.1 i).x * ((Z j.1 i).e.p * y i)))) c) ?_ ?_
    · simp only [k]
      simp only [mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_prod_type, Finset.sum_apply, point_entry, Matrix.map_apply, Plane.genericSystem, of_apply, map_mul, h.embeds, mul_assoc]
    replace null : ∑ i, (Z j.1 i).x * ((Z j.1 i).e.p * y i) = 0 := by simpa only [← mul_assoc] using! congrFun null j.1
    let f : Op A.L →+ 𝕌 := .mk' (fun y => (toFrame R (q j) *ᵥ A.ι ∘ ((inner R).act (deg j.2) _ 1 *ᵥ slice G j.2 y)) c) fun _ _ => by
      simp only [mulVec, dotProduct, Function.comp, slice, mul_add, Finset.sum_add_distrib, map_add]
    exact (map_sum f ..).symm.trans ((congrArg f null).trans f.map_zero)
  · rintro _ ⟨x, k, rfl⟩
    refine ⟨fun i l => x (i, l), funext₂ fun j l => ?_, funext fun _ => ?_⟩
    · replace k := congrFun k (j, l)
      simp only [Plane.trueSystem, LinearMap.pi_apply, LinearMap.sum_apply, Fintype.sum_prod_type] at k
      rw [NearSectionPair.onAll, blocks_apply, Finset.sum_apply]; simp only [NearSectionPair.on_apply, Pi.zero_apply]
      suffices ∀ b, b = deg l + T.deg 1 + o + T.deg (v + ((D : ℝ), (D : ℝ)) + 1) → ∑ i, ∑ s, Free.act L _ b ((Z j i).pair.2 l s) (x (i, s)) = 0 from this _ <| by
        rw [show whole (D + 1, D + 1) = 1 + ((D : ℝ), (D : ℝ)) by ext <;> simp [whole_apply, add_comm]]; simp only [map_add]; abel
      rintro _ rfl
      refine .trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_) k
      have w : Y.seq (QuaternionForms.move T.free ((Z j i).s l s)) ∈ Y.wideSec ↑(deg l + T.deg 1 + o - (deg s + o)) := by rw [add_right_comm, add_sub_right_comm]; exact (Z ..).near ..
      exact ((NearSectionPair.Maps.lim_ofSeq L _ _ w _).trans (Free.act_act L (wideSec_mono (T.step (w := v + ((D : ℝ), (D : ℝ)) + 1) (add_right_comm ..).le)
        (T.poly_mem pos (Z j i).e.jets.poly)) (by rwa [add_sub_add_right_eq_sub]) (x (i, s)))).symm
    rw [output_apply, NearSectionPair.push_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => (NearSectionPair.Maps.lim_ofSeq L _ _
      (wideSec_mono (le_of_eq (congrArg _ (by simp))) (spread_near (T := T) (o := o) (t i) r l)) _).symm
  simp only [map_sum, point_fold, Finset.sum_apply]
  simp only [mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_prod_type, Matrix.map_apply, NearSectionPair.pushMat, of_apply, h.embeds]

set_option maxHeartbeats 800000 in
theorem exists_pinned (x : Matrix α β _) (mem : ∀ i j, x i j ∈ pairs Γ G) : ∃ u, IsPinned G W Φ x u := by
  refine closure_linearise (S := ⋃ D, .range (Polar.pair (W := Γ) (D := D) (G := G))) (p := fun x => ∃ u, IsPinned G W Φ x u) (fun s => Set.mem_iUnion_of_mem 0 (Set.mem_range.2 (exists_sign Γ G 0 s))) (fun x m => ?_) ?_ x mem
  · obtain ⟨D, k⟩ := Eventually.exists (f := (atTop : Filter ℕ)) <| eventually_all.2 fun i => eventually_all.2 fun j => show ∀ᶠ D in atTop, ∃ e : Polar Γ G D, e.pair = x i j from
      let ⟨C, e, k⟩ := Set.mem_iUnion.1 (m i j); (eventually_ge_atTop C).mono fun _ l => (e.exists_mono l).imp fun _ h => h.trans k
    choose Z e using k
    exact ⟨_, Matrix.ext (M := .of (Z · · |>.pair)) e ▸ h.polar Z⟩
  rintro α β γ _ _ _ _ z x y ⟨u, near, all⟩
  have up := NearSectionPair.near_mono (T := T) (a := (deg · + o)) (whole_mono (le_self_add (a := u) (b := u)))
  have prod (i j) : ((x * y) i j).2 ∈ T.near (deg · + o) (whole (u + u)) := by
    rw [mul_apply, Prod.snd_sum, map_add]; exact sum_mem fun g _ => NearSectionPair.near_mul (near (.inl i) (.inr g)) (near (.inr g) (.inl j))
  refine ⟨u + u, fun i j => sub_mem (up (near (.inl i) (.inl j))) (prod i j), fun v null t r => ?_⟩
  refine ((all (Sum.elim v (-(y.map Prod.fst *ᵥ v))) ?_ (Sum.elim t 0) r).of_le fun w => ?_).anti (by simp)
  · rw [Matrix.map_sub _ fun _ _ => rfl, show (x * y).map Prod.fst = _ from Matrix.map_mul (f := RingHom.fst ..), sub_mulVec, ← mulVec_mulVec] at null
    rw [fromBlocks_map, fromBlocks_mulVec, Matrix.map_one _ rfl rfl]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_neg, one_mulVec, ← sub_eq_add_neg, sub_self]; exact (congrArg (Sum.elim · (0 : γ → Op A.L)) null).trans Sum.elim_zero_zero
  rintro _ ⟨m, k, rfl⟩
  exact ⟨(m <| .inl ·), kills_schur near (w + 1) k, funext fun _ => (output_eq ..).trans (.trans (by simp [spread_zero, NearSectionPair.on_zero]) (output_eq ..).symm)⟩

theorem pinned [Fact (Injects R)] (spans : T.Spans L (deg · + o)) {x : Matrix α β _} {u} (mem : ∀ i j, x i j ∈ pairs Γ G) (near : ∀ i j, (x i j).2 ∈ T.near (deg · + o) (whole u)) :
    IsPinned G W Φ x u := by
  obtain ⟨⟨w, low, all⟩, _, rank⟩ := And.intro (h.exists_pinned x mem) ((reflects Γ G h.clears spans).out x mem)
  have lim {u} (m) := (((reflects Γ G h.clears spans).change (w := u) rank m).grows.shift 1).diag
  refine ⟨near, fun y null t r => (all y null t r).mono (squeeze_zero (fun _ => div_nonneg (relLength_nonneg ..) (sq_nonneg _)) (fun n => ?_)
    (sub_self (Mx.rk (x.map Prod.fst)) ▸ (lim near).sub (lim (u := u + w) fun i j => NearSectionPair.near_mono (whole_mono le_self_add) (near i j))))⟩
  rw [← sub_div, show whole 1 = 1 by ext <;> simp [whole]]
  refine div_le_div_of_nonneg_right ((relLength_map_le₂ ..).trans ((relLength_mono₂ (ker_grows (x := x.map Prod.snd) low le_add_self _) le_rfl).trans
    ((mass_sub (ker_grows (w := u + w) (x := x.map Prod.snd) near le_self_add _)).ge.trans ?_))) (sq_nonneg _)
  have k (u) := mass_map (T.onAll L (deg · + o) (((n : ℝ), (n : ℝ)) + 1) (((n : ℝ), (n : ℝ)) + 1 + whole u) (x.map Prod.snd)) ⊤
  simp only [Submodule.map_top, top_inf_eq] at k
  exact (sub_eq_sub_iff_add_eq_add.2 ((add_comm ..).trans ((k _).trans (k u).symm))).le

theorem covers [Fact (Injects R)] (spans : T.Spans L (deg · + o)) {x : α → α → _} {u} (mem : ∀ i j, x i j ∈ pairs Γ G) (near : ∀ i j, (x i j).2 ∈ T.near (deg · + o) (whole u)) {τ : Type}
    (t : τ → Prime.blocks Y deg) {i r} {𝒩 : T.Family L fun _ : Unit => deg r + o}
    (le : ∀ g v, ∀ m ∈ solve (fun i j => T.on L (deg · + o) (v + 1) (v + 1 + whole u) (x i j).2) i, (fun _ => T.on L (deg · + o) _ (v + 1) (T.spread (t g)) m r) ∈ 𝒩 v) {y}
    (null : xs ((Op A.L)ᵐᵒᵖ ∙ y) (⨆ g, (solve (fun i j => left (x i j).1) i).map (left (G.fold (t g)))) = 0) :
    W.Covers Φ (fun _ : Unit => (R _ (G.isConvex r)).1.1) 𝒩 (line G r y) := by
  classical
  let V : Submodule (Op A.L)ᵐᵒᵖ (Op A.L) := {
    carrier := {y | W.Covers Φ (fun _ : Unit => (R _ (G.isConvex r)).1.1) 𝒩 (line G r y)}
    zero_mem' := Covers.bot.anti (Submodule.span_singleton_eq_bot.2 (by rw [map_zero]; rfl)).le
    add_mem' := fun p q => (Covers.sup p q).anti ((Submodule.span_singleton_le_iff_mem ..).2 (by
      rw [map_add]; exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) (Submodule.mem_span_singleton_self _)))
    smul_mem' := fun c _ p => Covers.anti p ((Submodule.span_singleton_le_iff_mem ..).2 (Submodule.mem_span_singleton.2 ⟨.op (A.ι c.unop), funext fun _ => by
      simp [point, slice, mulVec, dotProduct, Finset.sum_mul, mul_assoc]⟩)) }
  replace le : ⨆ g, (solve (fun i j => left (x i j).1) i).map (left (G.fold (t g))) ≤ V := iSup_le fun g => by
    rintro _ ⟨_, m, rfl⟩
    obtain ⟨v, k, rfl⟩ := mem_solve.1 m
    refine (((h.pinned spans (x := .of x) mem near).2 v (funext k) (Pi.single i (t g)) r).of_le fun w => ?_).anti (by rw [Fintype.sum_eq_single i fun _ n => by simp [n], Pi.single_eq_same]; rfl)
    rintro _ ⟨m, k, rfl⟩
    refine Eq.subst (motive := (· ∈ 𝒩 w)) (.symm <| funext fun _ => ?_) (le g w (m i) ⟨m, k, rfl⟩)
    rw [output_eq, Fintype.sum_eq_single i fun _ n => by simp [n, spread_zero, NearSectionPair.on_zero], Pi.single_eq_same]
  refine .of_near fun ε p => ?_
  obtain ⟨s, small⟩ := exists_part (fun y : V => (Op A.L)ᵐᵒᵖ ∙ y.1) p
  refine ⟨⨆ y : s, line G r y.1.1, Finset.sup_univ_eq_iSup (fun y : s => line G r y.1.1) ▸ Covers.sum _ (·.1.2), ?_⟩
  have k := relLength_iSup_line_le G r (fun _ : Unit => y) fun y : s => y.1.1
  rw [iSup_const, iSup_const] at k
  exact k.trans ((relLength_triangle₂ ..).trans ((add_le_add null.le ((relLength_mono₂ (le.trans fun y m =>
    Submodule.mem_iSup_of_mem (p := fun y : V => (Op A.L)ᵐᵒᵖ ∙ y.1) ⟨y, m⟩ (Submodule.mem_span_singleton_self y)) le_rfl).trans small)).trans_eq (zero_add _)))

end FormsAsCovers.Summit.Prime.Yoneda.Sites.Agree
