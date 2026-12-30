import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.AlmostIsomorphicModules

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory QuaternionForms RamanujanBound Ram Filter Topology Robustness Robustness.Link.Wide Tests.Filtration Matrix
open GaussianFoundations.Laurent (OpField UltraPower)
open Summit.Model (dim reach blockRank)
open Products.Rough (ex dm Finite' HasLengths ex_mono)
open Robustness.Values (fwd bwd mem_fwd mem_relationPreimage_iff)
open Robustness.Link (kos)
open Robustness.Covers (Cvx)
open Weak (Rows ample)
open Transport (IsAmple)
open Grand.Limit (Divisors IsConvex)
open Grand.Variety (late)

variable {P A ι L : Type} [Divisors P] [Ring A] [OpField L] {d N : ℕ} {F : Tests.Filtration (convex P) d A} {H : (convex P).Convex} {K K' : ι → Type} [∀ i, OpField (K i)]
  [∀ i, OpField (K' i)] {𝒰 : Ultrafilter ι} {h : ι → Deg H} {𝒵 𝒱 : ι → Set (Deg H)} {η : ℝ}

local notation "𝐡" => Tests.Space.polar H

structure Mild (𝒰 : Ultrafilter ι) (h : ι → Deg H) (𝒵 𝒱 : ι → Set (Deg H)) (V : ∀ i, GrMod (F.deg H) (ModuleCat.{0} (K i)ᵐᵒᵖ)) : Prop where
  space (i : ι) {a : Deg H} : Cvx a → IsLat (K i) ((V i).obj a)
  unit (i : ι) {a : Deg H} : Cvx a → ∀ z ∈ 𝒱 i, reach (V i) a (a + z) 1 = dim (V i) a ∧ dim (V i) (a + z) = dim (V i) a
  kill (i : ι) {a : Deg H} : Cvx a → ∀ z ∈ 𝒵 i, Cvx (a + z) → reach (V i) a (a + z) 1 = 0
  smooth : ∀ l ∈ insert 𝒰.1 (Set.range pure), ∀ T : ℝ, ∀ ε > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ᶠ i in l, ∀ ⦃a⦄, Cvx a → Cvx (T • h i - a) →
    θ * dim (V i) a ≤ ε ∧ ∀ ⦃v⦄, ample H v → 0 ≤ v.1 → Cvx (θ • h i - v) → Loses (V i) a v ε

structure Suits (N : ℕ) (h : Deg H) (𝒵 𝒱 : Set (Deg H)) : Prop where
  ample : ample H h
  pos : 0 ≤ h.1
  kill : ∀ z ∈ 𝒵, 0 ≤ z.1 ∧ Robustness.Covers.In (N : ℝ)⁻¹ h z
  pole : ∀ z ∈ 𝒱, (IsConvex z.1 ∧ 0 ≤ z.1) ∧ IsConvex (h - z).1

theorem Suits.nef {h : Deg H} {𝒵 𝒱} (s : Suits N h 𝒵 𝒱) : Cvx h := Weak.isConvex_of_ample s.ample

theorem ample_smul {h : Deg H} {x : ℝ} (p : 0 < x) : ample H h → ample H (x • h) := fun ⟨δ, q, c⟩ => ⟨x * δ, mul_pos p q, ((Cvx.of (a := h - δ • 𝐡) c).smul p.le).congr (b := x • h - (x * δ) • 𝐡)⟩

theorem reach_twist (V : GrMod (F.deg H) (ModuleCat.{0} Lᵐᵒᵖ)) (a b g s) : reach (V.twist g) a b s = reach V (a + g) (b + g) s := by
  simp only [reach, add_sub_add_right_eq_sub]

theorem dim_twist (V : GrMod (F.deg H) (ModuleCat.{0} Lᵐᵒᵖ)) (a g) : dim (V.twist g) a = dim V (a + g) := rfl

namespace Mild

variable {V : ∀ i, GrMod (F.deg H) (ModuleCat.{0} (K i)ᵐᵒᵖ)} (m : Mild 𝒰 h 𝒵 𝒱 V)
include m

theorem twist (cv : ∀ i, Cvx (h i)) (n : ℕ) : Mild 𝒰 h 𝒵 𝒱 fun i => (V i).twist (n • h i) := by
  have up {i a} (c : Cvx a) : Cvx (a + n • h i) := (c.add ((cv i).smul n.cast_nonneg)).congr
  refine ⟨fun i _ c => m.space i (up c), fun i a c z k => ?_, fun i a c z k l => ?_, fun l k T ε p => (m.smooth l k (T + n) ε p).mono fun θ k => k.mono fun i k a c l =>
    (k (up c) l.congr).imp_right fun k v x y z s o u => ?_⟩ <;> simp only [reach_twist, dim_twist] <;> rw [add_right_comm a]
  exacts [m.unit i (up c) z k, m.kill i (up c) z k (up (i := i) l).congr, k x y z s o u]

theorem areFirm [F.IsWhole] (s : ∀ i, Suits N (h i) (𝒵 i) (𝒱 i)) : AreBoundedUniformlyThick (F := fun _ => F) (H := fun _ => H) (K := K) N 𝒰 h 𝒵 𝒱 V := by
  have row i {n} (l : n ∈ Finset.Icc 1 N) : Cvx (n • h i) ∧ Cvx ((N : ℝ) • h i - n • h i) :=
    ⟨((s i).nef.smul n.cast_nonneg).congr, ((s i).nef.smul (sub_nonneg.2 (Nat.cast_le.2 (Finset.mem_Icc.1 l).2))).congr⟩
  refine ⟨(s · |>.ample), fun i => ⟨m.space i, m.unit i, m.kill i, fun {a} c ε p => ?_⟩, (s · |>.kill), (s · |>.pole), ?_, fun ε p => ?_⟩
  · obtain ⟨T, -, l⟩ := (IsAmple.eventually (A := F.rich H) (s i).ample a).exists
    filter_upwards [m.smooth _ (.inr ⟨i, rfl⟩) T ε p, self_mem_nhdsWithin] with θ k z using (k c l).2 (ample_smul z (s i).ample) (smul_nonneg (le_of_lt z) (s i).pos) Cvx.zero.congr
  · obtain ⟨θ, k, z⟩ := ((m.smooth _ (.inl rfl) N 1 one_pos).and self_mem_nhdsWithin).exists
    exact ⟨_, k.mono fun i k n l => (le_div_iff₀' z).2 (k (row i l).1 (row i l).2).1⟩
  filter_upwards [m.smooth _ (.inl rfl) N ε p, self_mem_nhdsWithin] with θ k z
  exact k.mono fun i k n l => (k (row i l).1 (row i l).2).2 (ample_smul z (s i).ample) (smul_nonneg (le_of_lt z) (s i).pos) Cvx.zero.congr

end Mild

variable {X : Summit.Model P d} {Y : X.Over}

theorem Mild.wide {V : ∀ i, GrMod (Y.all.deg H) (ModuleCat.{0} (K i)ᵐᵒᵖ)} {W : ∀ i, GrMod (Y.wide.deg H) (ModuleCat.{0} (K' i)ᵐᵒᵖ)} (m : Mild 𝒰 h 𝒵 𝒱 V) (big : X.IsBig H)
    (s : ∀ i, Suits N (h i) (𝒵 i) (𝒱 i)) (w : ∀ i, Widens (V i) (W i)) : Mild 𝒰 h 𝒵 𝒱 W := by
  refine ⟨fun i => (w i).space, fun i a c z k => ?_, fun i a c z k l => ?_, fun l k T ε p => ?_⟩
  · obtain ⟨⟨x, y⟩, -⟩ := (s i).pole z k
    rw [(w i).reach_one c (c.add (.of x)) (le_add_of_nonneg_right y), (w i).dim_eq c, (w i).dim_eq (c.add (.of x))]; exact m.unit i c z k
  · rw [(w i).reach_one c l (le_add_of_nonneg_right ((s i).kill z k).1), m.kill i c z k l]
  obtain ⟨θ, k, z⟩ := ((m.smooth l k T _ (div_pos p three_pos)).and self_mem_nhdsWithin).exists
  filter_upwards [Ioc_mem_nhdsGT (half_pos z)] with t ⟨_, le⟩
  refine k.mono fun i k a c top => ⟨by rw [(w i).dim_eq c]; nlinarith [(k c top).1, Summit.Model.dim_nonneg (M := V i) (a := a)], fun v x y low => ?_⟩
  have two : Cvx (θ • h i - (v + v)) := ((low.add ((s i).nef.smul (sub_nonneg.2 le))).smul zero_le_two).congr
  exact mul_div_cancel₀ ε three_ne_zero ▸ (w i).loses big (fun c => Rk_ne_top (m.space i c).fg_top _) c x y ((k c top).2 x y (two.add (.of (Weak.isConvex_of_ample x))).congr)
    ((k c top).2 ((ample H).add x (Weak.isConvex_of_ample x)) (add_nonneg y y) two)

def ConstRankBounded (V : GrMod (Y.all.deg H) (ModuleCat.{0} Lᵐᵒᵖ)) : Prop := ∀ ⦃a⦄, Cvx a → ∀ c, reach V a a (Y.const c) ≤ ‖UltraPower.mk late c‖ * dim V a

theorem blockRank_move {α β : Type} [Fintype α] [Fintype β] {V : GrMod (Y.all.deg H) (ModuleCat.{0} Lᵐᵒᵖ)} {a : α → Deg H} {b : β → Deg H} {s : β → α → Y.Ring}
    (m : ∀ j i, s j i ∈ Y.all.sec ↑(b j - a i)) (J) :
    blockRank V a b (fun j i => Y.all.of (b j - a i) ((moveHom J).compLeft ℕ (s j i))) = blockRank V a b fun j i => Y.all.of (b j - a i) (s j i) := by
  have le {s t : β → α → Y.Ring} (m : ∀ j i, s j i ∈ Y.all.sec ↑(b j - a i)) (u v) (e : ∀ j i, t j i = Y.const u * (s j i * Y.const v)) :
      Rk (Summit.Model.block V a b fun j i => Y.all.of (b j - a i) (t j i)).range ⊥ ≤ Rk (Summit.Model.block V a b fun j i => Y.all.of (b j - a i) (s j i)).range ⊥ := by
    refine (Rk.mono_left ?_).trans ((Rk.map_left (.piMap fun j => (V.act (b j) (b j) (Y.all.of (b j - b j) (Y.const u))).hom) _ ⊥).trans_le (Rk.anti_right bot_le))
    rintro _ ⟨x, rfl⟩
    refine ⟨_, ⟨fun i => V.act (a i) (a i) (Y.all.of (a i - a i) (Y.const v)) (x i), rfl⟩, funext fun j => ?_⟩
    have k := Summit.Model.Over.const_mem_sub (Y := Y) (H := H)
    simp only [LinearMap.coe_piMap, Pi.map_apply, Summit.Model.block_apply, map_sum, e, ← act_of V (Y.all.mul_mem_sub (k v _) (m j _)) (k u _), ← act_of V (k v _) (m j _)]; rfl
  obtain ⟨x, all⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range fun p : β × α × ℕ => s p.1 p.2.1 p.2.2)
  obtain ⟨g, move⟩ := Grand.Variety.exists_move_on J (Set.countable_range x)
  obtain ⟨_, ⟨θ, rfl⟩, -, e⟩ := Grand.Variety.Serves.out (K := UltraPower Y.K late) g ∅ x Set.countable_empty nofun
  let w : Y.Ringˣ := .map ((Y.const.comp (Pi.constRingHom ℕ _)).toMonoidHom) θ
  replace e j i : (moveHom J).compLeft ℕ (s j i) * w = w * s j i := funext fun n => by
    obtain ⟨k, q⟩ := all ⟨(j, i, n), rfl⟩; exact (congrArg (· * _) (move _ ⟨k, q⟩)).trans (q ▸ e k).symm
  exact congrArg ENNReal.toReal ((le m (fun _ => θ) (fun _ => ↑θ⁻¹) fun j i => (w.eq_mul_inv_iff_mul_eq.2 (e j i)).trans (mul_assoc ..)).antisymm
    (le (move_mem J <| m · ·) (fun _ => ↑θ⁻¹) (fun _ => θ) fun j i => (w.eq_inv_mul_iff_mul_eq).2 (e j i).symm))

theorem exists_rows {V : GrMod (Y.all.deg H) (ModuleCat.{0} Lᵐᵒᵖ)} (space : ∀ {a}, ample H a → IsLat L (V.obj a)) : ∃ (n : _) (R : Rows L (ample H) n Y.all.sec) (f : ∀ a, V.obj a →ₗ[Lᵐᵒᵖ] _),
    (∀ {a}, ample H a → Function.Injective (f a) ∧ (f a).range = Mx.img (R.act a a 1)) ∧
      ∀ {a b s}, ample H a → ample H b → s ∈ Y.all.sec ↑(b - a) → ∀ v, R.act a b s *ᵥ f a v = f b (V.act a b (Y.all.of (b - a) s) v) := by
  have each a : ∃ (n : ℕ) (f : V.obj a →ₗ[Lᵐᵒᵖ] Fin n → L) (E : _), ample H a → Summit.Model.Shows f E := by
    by_cases g : ample H a; swap; exact ⟨0, 0, 0, (g · |>.elim)⟩
    exact (ENNReal.exists_nat_gt (Rk_ne_top (space g).fg_top ⊥)).imp fun _ l => (Summit.Model.exists_embedding l.le).imp fun _ z => (Summit.Model.exists_shows z).imp fun _ k _ => k
  choose n f E k using each
  have eq {a b} {x y : Matrix (Fin (n b)) (Fin (n a)) L} (g : ample H a) (p : x * E a = x) (q : y * E a = y) (e : ∀ v, x *ᵥ f a v = y *ᵥ f a v) : x = y := p.symm.trans (((k a g).ext e).trans q)
  obtain ⟨R, spec⟩ := Rows.exists_of (G := ample H) (K := L) (n := n) Y.all.one_mem_sub (fun a b s x => x * E a = x ∧ ∀ v, x *ᵥ f a v = f b (V.act a b (Y.all.of (b - a) s) v))
    (fun {a b s} g _ _ => (k a g).exists_matrix (f b ∘ₗ (V.act a b (Y.all.of (b - a) s)).hom))
    (fun g _ m l p q r => eq g r.1 (by rw [Matrix.add_mul, p.1, q.1]) (by simp [add_mulVec, p.2, q.2, r.2, of_add m l]))
    fun g _ _ m l p q => ⟨Y.all.mul_mem_sub m l, fun _ r => eq g (by rw [Matrix.mul_assoc, p.1]) r.1 (by simp [← mulVec_mulVec, p.2, q.2, r.2, ← act_of V m l])⟩
  refine ⟨n, R, f, fun {a} g => ?_, fun p q m => (spec p q m).2⟩
  have := space g; have p := spec g g (R.one a)
  rw [eq g p.1 (k a g).idem (by simp [p.2, (k a g).fix, of_one])]
  exact ⟨LinearMap.ker_eq_bot.1 (bot_unique (QuaternionForms.saturated_bot (k a g).1)), le_antisymm (fun _ ⟨v, e⟩ => ⟨_, ((k a g).fix v).trans e⟩) ((Summit.Model.saturated_range (f a)) (k a g).dense)⟩

theorem tight_range {Z U V W : Type} [AddCommGroup Z] [Module Lᵐᵒᵖ Z] [AddCommGroup U] [Module Lᵐᵒᵖ U] [AddCommGroup V] [Module Lᵐᵒᵖ V] [AddCommGroup W] [Module Lᵐᵒᵖ W] [Finite' L U]
    {α : Z →ₗ[Lᵐᵒᵖ] U} {β : Z →ₗ[Lᵐᵒᵖ] V} {f : V →ₗ[Lᵐᵒᵖ] W} (η0 : 0 ≤ η) (inj : Function.Injective f) (l : Exact.off Rk α ≤ .ofReal η ∧ Exact.off Rk β ≤ .ofReal η) :
    Tight (α.prod (f ∘ₗ β)).range f.range (2 * η) := by
  have le {x : ENNReal} (l : x ≤ .ofReal η) : x.toReal ≤ 2 * η := (ENNReal.toReal_le_of_le_ofReal η0 l).trans (by linarith)
  refine ⟨le ((Rk.anti_right ?_).trans (le_add_self.trans l.1)), le ((Rk.mono f.range_eq_map.le ?_).trans ((Rk.map_le f ..).trans (le_add_self.trans l.2))),
    le ((Rk.mono ?_ (Submodule.map_bot α).le).trans ((Rk.map_le α ..).trans (le_self_add.trans l.2))), ?_⟩
  · rintro _ ⟨v, rfl⟩; exact mem_relationPreimage_iff.2 ⟨_, trivial, v, rfl⟩
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact mem_fwd.2 ⟨_, trivial, v, rfl⟩
  · intro _ m; obtain ⟨_, z, v, ⟨⟩⟩ := mem_relationPreimage_iff.1 m; exact ⟨v, inj (z.trans f.map_zero.symm), rfl⟩
  rw [f.range_eq_map, Products.Rough.length_map_of_injective inj]
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg (by positivity)) ?_
  grw [(finite_of_off l.2).2, (finite_of_off l.1).1, ENNReal.ofReal_add (Products.Rough.ex_nonneg ..) (by positivity), two_mul, ENNReal.ofReal_add η0 η0, add_assoc]
  exact add_le_add (ENNReal.ofReal_toReal (Rk.ne_top _ _)).ge le_rfl

theorem blockRank_one (V : GrMod (Y.all.deg H) (ModuleCat.{0} Lᵐᵒᵖ)) (a b s) : blockRank V (fun _ : Unit => a) (fun _ : Unit => b) (fun _ _ => Y.all.of (b - a) s) = reach V a b s := by
  refine (Products.Rough.length_map_of_injective (LinearEquiv.funUnique Unit Lᵐᵒᵖ _).injective _).symm.trans (congrArg dm (le_antisymm ?_ ?_))
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨v (), by simp⟩
  · rintro _ ⟨v, rfl⟩; exact ⟨_, ⟨fun _ => v, rfl⟩, by simp⟩

theorem widens_of {L' : Type} [OpField L'] [big : Fact (X.IsBig H)] {V : GrMod (Y.all.deg H) (ModuleCat.{0} Lᵐᵒᵖ)} {n J χ} {R : Rows L (ample H) n Y.all.sec} {W : Rows L' _ _ _}
    (t : Termwise χ (moved J R) W) (f : ∀ a, V.obj a →ₗ[Lᵐᵒᵖ] _) (shows : ∀ {a}, ample H a → Function.Injective (f a) ∧ (f a).range = Mx.img (R.act a a 1))
    (comm : ∀ {a b s}, ample H a → ample H b → s ∈ Y.all.sec ↑(b - a) → ∀ v, R.act a b s *ᵥ f a v = f b (V.act a b (Y.all.of (b - a) s) v)) {u} (g : ample H u) :
    Widens (V.twist u) (Cone.of Y.wide W g).module := by
  have up {a} (c : IsConvex a.1) : ample H (a + u) := add_comm u a ▸ (ample H).add g c
  have key {α β : Type} [Fintype α] [Fintype β] {a : α → Deg H} {b : β → Deg H} {s : β → α → Y.Ring} (p : ∀ i, IsConvex (a i).1) (q : ∀ j, IsConvex (b j).1) (m : ∀ j i, s j i ∈ Y.all.sec ↑(b j - a i)) :
      blockRank (V.twist u) a b (fun j i => Y.all.of (b j - a i) (s j i)) = Mx.rk (.of fun (p : Σ j, Fin (n (b j + u))) (q : Σ i, Fin (n (a i + u))) => (moved J R).act (a q.1 + u) (b p.1 + u) (s p.1 q.1) p.2 q.2) := by
    have k j i := mem_shift (move_mem J (m j i)) u
    refine (blockRank_move m J).symm.trans (blockRank_eq (fun _ => f _) (fun _ => f _) (fun j => (shows (up (q j))).1) (fun j i => (moved J R).act (a i + u) (b j + u) (s j i))
      (fun i w => ((shows (up (p i))).2.ge ⟨w, rfl⟩).imp fun v e j => ?_) fun j i v => .symm ((comm (up (p i)) (up (q j)) (k j i) v).trans (by rw [add_sub_add_right_eq_sub])))
    exact (congrArg _ e).trans ((mulVec_mulVec ..).trans (congrArg (· *ᵥ w) (R.mul_one (k j i))))
  refine ⟨Cone.isLat _, fun {α β _ _ a b} x p q => ?_, fun {a b s} p q c m => ?_⟩
  · obtain ⟨s, m, e⟩ := exists_block a b x
    rw [e, e (V.twist u), blockRank_res _ _ m, key p q m]
    refine (Cone.blockRank_of _ p q ((Y.constantSectionMap H).mem <| m · ·)).trans (.trans (congrArg _ (Matrix.ext fun j i => ?_)) (rk_map (χ.comp (RingHom.comp mk₃ (Pi.constRingHom _ L))) _))
    exact congrFun₂ (t (a := a i.1 + u) (b := b j.1 + u) (t := fun _ => s j.1 i.1) fun _ => mem_shift (m j.1 i.1) u) j.2 i.2
  rw [Cone.reach_eq _ p q (seq_wide big.out m c), show (Cone.of Y.wide W g).act a b (Y.seq s) = _ from t (fun k => mem_shift (m k) u), rk_map]
  refine (Summit.Model.tendsto_limitMatrix _).congr fun k => ?_
  rw [← blockRank_one, key (α := Unit) (β := Unit) (a := fun _ => a) (b := fun _ => b) (s := fun _ _ => s k) (fun _ => p) (fun _ => q) fun _ _ => m k,
    ← Values.rk_reindex _ (.uniqueSigma fun _ : Unit => Fin (n (b + u))) (.uniqueSigma fun _ : Unit => Fin (n (a + u)))]
  exact congrArg _ (Matrix.ext fun ⟨⟨⟩, _⟩ ⟨⟨⟩, _⟩ => rfl)

set_option maxHeartbeats 800000 in
theorem Mild.exists_widens {𝕋 : ι → Summit.Near.EvenSiteBaseChange Y} [big : Fact (X.IsBig H)] {V : ∀ i, GrMod (Y.all.deg H) (ModuleCat.{0} (𝕋 i).base.Cᵐᵒᵖ)} (m : Mild (K := (𝕋 · |>.base.C)) 𝒰 h 𝒵 𝒱 V) {i}
    (fair : ConstRankBounded (V i)) (am : IsAmple (Y.all.rich H) (h i)) {u} (g : ample H u) (η0 : 0 ≤ η) (k) (M) [HasLengths M] {F : (𝕋 i).base.flat.Mod H} [HasLengths F] (S : Products.GradedSubmodules F) :
    ∃ (n : _) (W : Rows _ _ n _) (Ω : Tied (Products.GradedSubmodules.quot S) W), (∀ φ : _ →+* (𝕋 i).base.flat.C, Widens ((V i).twist u) (Cone.of Y.wide (W.map φ) g).module) ∧
      (Values.Linked (h i) (k + 1) (2 * η) M S → Joins M (V i) (ray (h i) (k + 1)) η → (∃ 𝔸 : Axes (Y.all.deg H) d, 𝔸.h = h i ∧ ∀ a ∈ ray (h i) (k + 1), kos Rk M 𝔸.cen (h i) a ≤ .ofReal η) →
        ∀ a ∈ ray (h i) k, Tight (Ω.row a) (Mx.img (W.act a a 1)) ((4 * (d + 2) ^ (k + 1) + 2 * (d + 5) : ℕ) * η)) := by
  have cv {a} (g : ample H a) : Cvx a := Weak.isConvex_of_ample g
  obtain ⟨n, R, f, shows, comm⟩ := exists_rows fun g => m.space i (cv g)
  have rank {a b s} (p : ample H a) (q : ample H b) (k : s ∈ Y.all.sec ↑(b - a : Deg H)) : Mx.rk (R.act a b s) = reach (V i) a b s := by
    rw [← R.mul_one k, ← Values.dim_img_eq_rank, Mx.img_mul, ← (shows p).2, ← LinearMap.range_comp, show Mx.lin _ ∘ₗ f a = f b ∘ₗ ((V i).act a b _).hom from LinearMap.ext (comm p q k),
      LinearMap.range_comp, Products.Rough.length_map_of_injective (shows q).1]; rfl
  have len {a} (g : ample H a) : R.dim a = dim (V i) a := (rank g g (R.one a)).trans Summit.Model.reach_one
  have thin (a : Deg H) {ε} (p : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ b, ample H b → Cvx (a - b) → R.dim (b + θ • 𝐡) ≤ R.dim b + ε ∧ R.Kernels b (θ • 𝐡) ε := by
    obtain ⟨T, -, l⟩ := (am.eventually a).exists
    obtain ⟨δ, k, z⟩ := ((m.smooth _ (.inr ⟨i, rfl⟩) T ε p).and self_mem_nhdsWithin).exists
    filter_upwards [Robustness.Covers.eventually_narrow am z] with θ ⟨z, low⟩ b g c
    have up := (ample H).up g z
    have key s o u : R.dim b + R.dim (b + θ • 𝐡) - 2 * Mx.rk (R.act b (b + θ • 𝐡) s) ≤ ε := len g ▸ len up ▸ rank g up (Summit.Model.Over.mem_step o b) ▸
      (k (cv g) ((Cvx.of (a := T • h i - a) l).add c).congr).2 (ample_smul z (IsAmple.polar (A := Y.all.rich H))) (big.out.smul z).nonneg low s o u
    obtain ⟨x, o, u⟩ := Y.exists_central (big.out.smul z).1
    exact ⟨by linarith only [key x o u, R.rk_le_left (Summit.Model.Over.mem_step (u := θ • 𝐡) o b)], fun s o u => by linarith only [key s o u, R.rk_le_right (Summit.Model.Over.mem_step o b)]⟩
  have stiff : Stiff R := ⟨fun a c => by
      by_cases g : ample H a; rw [rank g g (Summit.Model.Over.const_mem_sub c a), len g]; exact fair (cv g) c
      rw [R.off _ (g ·.1), Mx.rk_zero]; exact mul_nonneg (norm_nonneg _) (R.dim_nonneg a),
    fun {a _} g p => (thin a p).mono fun _ k => k a g Cvx.zero.congr, fun {a _} g p => ((thin a p).and (((ample H).down g).and self_mem_nhdsWithin)).mono fun θ k => by
      simpa only [sub_add_cancel] using k.1 _ k.2.1 (Cvx.polar.smul (le_of_lt k.2.2)).congr⟩
  have widens {J χ} {W : Rows (𝕋 i).base.flat.C _ _ _} (t : Termwise χ (moved J R) W) (φ : _ →+* (𝕋 i).base.flat.C) : Widens ((V i).twist u) (Cone.of Y.wide (W.map φ) g).module :=
    widens_of (χ := φ.comp χ) (fun _ _ _ m => congrArg (Matrix.map · φ) (t m)) f shows comm g
  by_cases good : Values.Linked (h i) (k + 1) (2 * η) M S ∧ Joins M (V i) (ray (h i) (k + 1)) η ∧ ∃ 𝔸 : Axes (Y.all.deg H) d, 𝔸.h = h i ∧ ∀ a ∈ ray (h i) (k + 1), kos Rk M 𝔸.cen (h i) a ≤ .ofReal η
  swap
  · obtain ⟨W, t⟩ := (stiff.moved (.refl _)).exists_wide big.out (.id _)
    exact ⟨n, W, ⟨⊥, by simp +contextual, by simp +contextual⟩, widens t, fun a b c => (good ⟨a, b, c⟩).elim⟩
  obtain ⟨link, ⟨Z, α, β, near⟩, 𝔸, deg, reg⟩ := good
  obtain ⟨Z', eq⟩ := Values.Rel.exists_eq (R := R) (M := M) (fun a => ((α.app a).hom.prod (f a ∘ₗ (β.app a).hom)).range)
    (fun g ⟨v, e⟩ => by obtain ⟨-, rfl⟩ := Prod.mk.inj e; exact (comm g g (R.one _) _).trans (by simp [of_one])) fun {a b s _ _} p q k ⟨v, e⟩ => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨Z.act a b (Y.all.of (b - a) s) v, Prod.ext (Products.Rough.hom_act α ..) ((congrArg (f b) (Products.Rough.hom_act β ..)).trans (comm p q k _).symm)⟩
  obtain ⟨J, χ, W, Ω, t, tight⟩ := exists_tied link am stiff Z' (x := (Y.all.value <| 𝔸.x ·)) (fun j => value_mem (deg ▸ 𝔸.mem j)) fun j l => by
    have g := Values.ample_nsmul am l.1
    have := m.space i (cv g)
    refine ⟨eq g ▸ (shows g).2 ▸ tight_range η0 (shows g).1 (near _ ⟨j, l, rfl⟩), le_trans (ENNReal.toReal_le_of_le_ofReal η0 ?_) (by linarith only [η0])⟩
    simpa only [Axes.cen, fun j => of_value (deg ▸ 𝔸.mem j)] using! (socle_le_kos 𝔸.cen (c := j • h i) (a := j • h i) (by module) (add_smul ..).symm).trans (reg _ ⟨j, l, rfl⟩)
  exact ⟨n, W, Ω, widens t, fun _ _ _ => Set.forall_mem_image.2 fun j l => by convert tight j l using 1; push_cast; ring⟩

end FormsAsCovers.Summit.Prime.StrongRankDescent
