import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.KernelCover

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost)
open scoped ENNReal
variable {P V : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {c : Numbers} {Y Y' : X.Over} {H : (convex P).Convex} {a b D : Deg H} {δ r : ℝ}

theorem pull_broad (J) {w s} : X.self.IsBroad w s → Y.IsBroad w (pullRing Y J s) := fun ⟨A, B, a, b, l, h⟩ => by
  obtain ⟨y, chart, m⟩ := Diagonal.PartialClassEmbedding.exists_ground Y a
  refine ⟨A, B, a, b, l, fun _ => mul_mem_of_chart chart a (B := B) (fun i => ?_) b (add_comm ..).le⟩
  obtain ⟨-, z, k, e⟩ := m i
  rw [← (pull_central Y J (e ▸ (y i).2)).trans e, ← map_mul]; exact pull_mem Y J (h z k)

theorem broad_mul' {w D s t} (k : Y.IsBroad w s) (m : t ∈ Y.all.sec D) : t = 0 ∨ Y.IsBroad (w + D) (s * t) :=
  Or.imp id (fun ⟨V, Q, q, l, m⟩ => k.mul ((IsBroad.of_mem q.1 (.inr ⟨V, Q, q, le_rfl, m⟩)).mono l)) m

theorem mem_of_broad {w D s} (k : Y.IsBroad w s) (cv : IsConvex D) (e : w = D) : s ∈ Y.all.sec D := one_mul s ▸ k.mem cv (by simp [e]) (Y.all.one le_rfl)

section
variable [AddCommGroup V] [Module Y.Cᵐᵒᵖ V] (ρ : Y.Fn →+* Module.End Y.Cᵐᵒᵖ V) {U U' : Submodule Y.Cᵐᵒᵖ V} {D D' : P → ℝ} {s : Y.Ring}

def sectionProductClosure (U : Submodule Y.Cᵐᵒᵖ V) (D : P → ℝ) : Submodule Y.Cᵐᵒᵖ V := Rk.closure (⨆ s ∈ Y.all.sec D, U.map (ρ (Y.fn s)))

variable {ρ}

theorem le_sectionProductClosure (m : s ∈ Y.all.sec D) : U ≤ (sectionProductClosure ρ U D).comap (ρ (Y.fn s)) := Submodule.map_le_iff_le_comap.1 (le_trans (le_iSup₂_of_le s m le_rfl) (Rk.le_closure _))

theorem sectionProductClosure_le (c : Rk.Closed U') (h : ∀ s ∈ Y.all.sec D, U ≤ U'.comap (ρ (Y.fn s))) : sectionProductClosure ρ U D ≤ U' :=
  c ((Rk.closure_left ..).trans (Rk.eq_zero (iSup₂_le fun s m => Submodule.map_le_iff_le_comap.2 (h s m))))

theorem sectionProductClosure_maps (h : ∀ t ∈ Y.all.sec D, s * t ∈ Y.all.sec D') : sectionProductClosure ρ U D ≤ (sectionProductClosure ρ U D').comap (ρ (Y.fn s)) :=
  sectionProductClosure_le ((Rk.closed_closure _).comap _) fun t m v i => by simpa only [Submodule.mem_comap, ρ.map_mul, Y.fn.map_mul] using! le_sectionProductClosure (ρ := ρ) (h t m) i

def Part.IsClosedPlainImage (N : Part H ρ) : Prop := ∃ (M : Y.Mod H) (e : Into M ρ) (h : Deg H), IsPlain M ∧ ∀ a, Rk.Closed (N.row a) ∧ N.row a ≤ Rk.closure (e.val (a + h)).range

def Part.twist (N : Part H ρ) (h : Deg H) : Part H ρ := ⟨fun a => N.row (a + h), fun _ => N.ne_top _, fun _ _ _ m => N.maps (by rwa [add_sub_add_right_eq_sub])⟩

theorem Part.IsClosedPlainImage.twist {N : Part H ρ} (b) : N.IsClosedPlainImage → (N.twist b).IsClosedPlainImage | ⟨M, e, h, p, k⟩ => ⟨M, e, b + h, p, fun a => add_assoc a b h ▸ k _⟩
end

namespace Level
variable {g : Degrees X H} {𝒵 : Set (P → ℝ)} {M : Bool → Y.Mod H} {R : ∀ a, Submodule Y.Cᵐᵒᵖ ((total M).obj a)} {n : ℕ} (S : Level g c δ 𝒵 R Y' n (26 * c.range d) c.ω) (j : Bool)

theorem sectionProductClosure_le_lattice (x : Cvx b) {E} (l : E ≤ (b - (c.T / 4) • g.u).1) : sectionProductClosure S.ρ (S.Γ ((c.T / 4) • g.u)) E ≤ S.Γ b :=
  sectionProductClosure_le (S.free.closed x) fun _ m => S.free.maps (g.cu.smul c.quarter.le) x (Y'.sec_le l m)

def upper : Part H S.ρ where
  row D := sectionProductClosure S.ρ (S.Γ ((c.T / 4) • g.u)) ↑(D - g.h - (c.T / 4) • g.u)
  ne_top D Z := by
    obtain ⟨K, z, l⟩ := ((eventually_ge_atTop 0).and ((Transport.IsAmple.polar (A := Y.all.rich H)).eventually (D - g.h))).exists
    have x : Cvx (K • Tests.Space.polar H + (D - g.h)) := l.1
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((Rk.mono (S.sectionProductClosure_le_lattice x
      (sub_le_sub_right (le_add_of_nonneg_left (smul_nonneg z g.big.nonneg)) ((c.T / 4) • g.u).1)) bot_le).trans (S.free.len x).1)
  maps _ _ _ m := sectionProductClosure_maps fun _ k => Y'.sec_le (le_of_eq (by push_cast; module)) (Y'.all.mul m k)

theorem upper_eq (x : Cvx (D - g.h - (c.T / 4) • g.u)) : S.upper.row D = S.Γ (D - g.h) := (S.sectionProductClosure_le_lattice (x.add (g.cu.smul c.quarter.le)).congr le_rfl).antisymm
  ((S.lattice_eq (.refl _) x).ge.trans (gen_le (Rk.closed_closure _) fun _ m => le_sectionProductClosure (pull_mem _ _ m)))

theorem isLaid : S.upper.IsClosedPlainImage := by
  obtain ⟨E, -, -, e, -, eq⟩ := S.free
  refine ⟨E.M, e, -g.h, E.plain, fun a => ⟨Rk.closed_closure _, sectionProductClosure_le (Rk.closed_closure _) fun s m => ?_⟩⟩
  rw [eq _ (g.cu.smul c.quarter.le), ← Rk.closure_comap, ← sub_eq_add_neg]
  exact Rk.closure_mono fun _ ⟨v, k⟩ => ⟨_, k ▸ e.comm m v⟩

theorem broad_upper {s} (k : Y'.IsBroad (b.1 - a.1) s) (x : Cvx (b - g.h - (c.T / 4) • g.u)) : S.upper.row a ≤ (S.upper.row b).comap (S.ρ (Y'.fn s)) := sectionProductClosure_maps fun t m => by
  obtain rfl | k := broad_mul' k m
  exacts [by simp, mem_of_broad k x (by push_cast; module)]

def dead (D : Deg H) : Submodule Y'.Cᵐᵒᵖ S.V := ⨅ s, ⨅ _ : Y'.IsBroad (((c.K + 1) • g.p).1 - D.1) s, (S.Ker j ((c.K + 1) • g.p - g.h)).comap (S.ρ (Y'.fn s))

theorem mem_annihilated {v} : v ∈ S.dead j D ↔ ∀ s, Y'.IsBroad (((c.K + 1) • g.p).1 - D.1) s → S.ρ (Y'.fn s) v ∈ S.Ker j ((c.K + 1) • g.p - g.h) := by
  simp only [dead, Submodule.mem_iInf, Submodule.mem_comap]

def lower : Part H S.ρ where
  row D := S.upper.row D ⊓ S.dead j D
  ne_top D Z := ne_top_of_le_ne_top (S.upper.ne_top D Z) (Rk.mono_left inf_le_left)
  maps a b t m v h := ⟨S.upper.maps m h.1, (S.mem_annihilated j).2 fun s k => by
    rw [← Module.End.mul_apply, ← S.ρ.map_mul, ← Y'.fn.map_mul]
    obtain rfl | k := broad_mul' k m
    exacts [by simp, (S.mem_annihilated j).1 h.2 _ (k.mono (sub_add_sub_cancel ..).le)]⟩

theorem broad_lower {s} (k : Y'.IsBroad (b.1 - a.1) s) (x : Cvx (b - g.h - (c.T / 4) • g.u)) : (S.lower j).row a ≤ ((S.lower j).row b).comap (S.ρ (Y'.fn s)) := fun _ h =>
  ⟨S.broad_upper k x h.1, (S.mem_annihilated j).2 fun _ l => by simpa only [S.ρ.map_mul, Y'.fn.map_mul] using! (S.mem_annihilated j).1 h.2 _ ((l.mul k).mono (sub_add_sub_cancel ..).le)⟩

theorem lower_eq (x : Cvx (D - g.h - (c.T / 4) • g.u)) (y : Cvx (c.K • g.p - D)) : (S.lower j).row D = S.Ker j (D - g.h) := by
  have am := ample_of g.ample c.quarter x Y'
  have up : Cvx ((c.K + 1) • g.p - D) := (y.add g.cp).congr
  refine le_antisymm (fun v h => (S.kernel_eq (.refl _) j x y).le ⟨((S.upper_eq x).trans (S.lattice_eq _ x).symm).le h.1,
    (S.mem_vanishingSubmodule _ j).2 fun s k => (S.mem_annihilated j).1 h.2 _ (pull_broad _ k)⟩) (le_inf (((S.side j).shows.le am).trans (S.upper_eq x).ge)
      (le_iInf₂ fun s k => (S.side j).shows.maps am (ample_of g.ample c.quarter (x.add up).congr Y') ?_))
  rw [sub_sub_sub_cancel_right]; exact mem_of_broad k up rfl

variable (w : Window g c.T)
include w

theorem closed_lower (D) : Rk.Closed ((S.lower j).row D) := fun Z z => le_inf (Rk.closed_closure _ (bot_unique ((Rk.anti_right inf_le_left).trans z.le))) <|
  le_iInf₂ fun s k => ((S.side j).shows.closed (ample_of g.ample c.quarter (w.cvx (g.cp.smul (add_nonneg c.K0 zero_le_one))) Y')).comap _
    (bot_unique ((Rk.anti_right (inf_le_right.trans (iInf₂_le s k))).trans z.le))

theorem upper_le {z : Deg H} (m : z.1 ∈ 𝒵) (pos : 0 ≤ z.1) (small : In 1 g.p z) (D) : S.upper.row D ≤ (S.lower j).row (D + z) := fun v h => by
  refine ⟨S.upper.mono (le_add_of_nonneg_right pos) h, (S.mem_annihilated j).2 fun s k => ?_⟩
  have K0 := c.K0
  have d0 := d.cast_nonneg (α := ℝ)
  have x := w.cvx (D := (c.K + 1) • g.p - z) ((g.cp.smul K0).add small.2).congr
  have y := w.cvx (g.cp.smul (x := c.K + 1) (by positivity))
  refine (S.side j).shows.kills (ample_of g.ample c.quarter x Y') (ample_of g.ample c.quarter y Y') (S.deep j).plain (by simpa using pos) ?_
    ((S.upper_eq x).le (S.broad_upper (k.mono (le_of_eq (by push_cast; module))) x h))
  rw [sub_add_cancel, sub_add_cancel]
  exact (S.deep j).kills _ m pos _ _ ((in_range (k := c.K + 2) x small.1.congr (by positivity)).mono g.cp (by nlinarith))
    ((in_range (k := c.K + 1) y Cvx.zero.congr (by positivity)).mono g.cp (by nlinarith)) (sub_add_cancel ..)

end Level
end FormsAsCovers.Summit.Robustness.Covers
