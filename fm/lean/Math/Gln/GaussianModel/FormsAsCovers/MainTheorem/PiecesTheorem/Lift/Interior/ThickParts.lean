import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.SectionMaps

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

open Grand Grand.Variety Topology Yoneda
open Split (row)
open Ends (IsTied kernel defect)

variable {B : Ground} {A : B.Tame tripleUltrafilter} {F : Type} [OpField F] [Consts Y.C F] [Serves Y.C F] {E : Yoneda.Exchange Y.C F} {T : NearSectionPair H E} {N : Sites T A} {U V : GradedSubmodules M} {k l : ℕ}
  {Γ : Set (Deg H)} {u : Deg H}

local notation "𝐞" => emb (Up (Model.Over.C Y)) (Up F)
local notation "𝐊" i => (2 ^ i : ℕ) • (T.deg (1, 0) + T.deg (0, 1))

def IsThickBeyondDegree (R : Inner Y H A) (u : Deg H) : Prop := ∀ (c : B.Cell tripleUltrafilter) (e : Deg H), ∀ ε > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ m a b s, a = e ∨ b = e → b = a + θ • 𝐡 → Cvx (a - u).1 →
  Joins a b s → IsUnit (Y.seq s) → Mx.rk (R.act a a 1) + Mx.rk (R.act b b 1) - 2 * Mx.rk (R.on c m a b s) ≤ ε

theorem IsThickBeyondDegree.isThick {R : Inner Y H A} (h : IsThickBeyondDegree R 0) : R.IsThick := fun c e ε p => (h c e ε p).mono fun _ h m a b s x y j => h m a b s x y (convex_of j.1) j

open Sites Yoneda.NearSectionPair in
theorem isThickFrom {L : Flat fun _ => M} {n : Deg H → ℕ} (R : ∀ a : Deg H, Cvx a.1 → N.Row L (a + o) (n a)) (taut : IsTaut M) {r : Deg H → ℝ} (rank : ∀ a k, Mx.rk (R a k).P = r a)
    (size : ∀ a, n a = ⌈r a⌉₊) (cont : ∀ e, ∀ ε > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ a b : Deg H, a = e ∨ b = e → b = a + θ • 𝐡 → Cvx (a - u).1 → Cvx a.1 → Cvx b.1 → |r a - r b| ≤ ε) :
    IsThickBeyondDegree (Sites.inner R) u := fun c e ε p => by
  obtain ⟨t, pos, η, z, h⟩ := N.exists_onto (T := T) (L := L) c ⌈r e + ε / 2⌉₊ (show 0 < ε / 4 by positivity)
  filter_upwards [self_mem_nhdsWithin, cont e _ (half_pos p), taut.eventually_onto L (e + o + T.deg (t, t)) z] with θ θ0 near onto m a b s side eq far j unit
  have f := j.isFree T o
  have close : |r a - r b| ≤ ε / 2 ∧ r b ≤ r e + ε / 2 := by
    specialize near a b side eq far j.1 j.2
    refine ⟨near, ?_⟩; rcases side with rfl | rfl <;> linarith [(abs_le.1 near).1]
  specialize h (R a j.1).1.1 (R b j.2).1.1 (f.maps M) m ((size b).trans_le (Nat.ceil_mono close.2)) <| by
    rw [LinearMap.ext (Maps.lim_ofSeq L f.mem f.lies (Free.seq_mem f.mem (by rw [eq, add_sub_add_right_eq_sub, add_sub_cancel_left]; exact Divisors.smul_mem (le_of_lt θ0) H.2)))]
    refine onto (a + o + _) (b + o + _) _ (side.imp (congrArg (· + o + _)) (congrArg (· + o + _))) (by rw [eq]; abel) (by simpa using f.mem) ?_
    rw [QuaternionForms.map_move _ Y.seq seq_smul]; exact unit.map (moveHom T.free)
  have const {k} (x : Matrix (Fin k) (Fin k) (Up Y.C)) : N.Local (x.map 𝐞) := fun _ _ => N.mem_ring.2 (N.isLocal (N.order.const _))
  have loc : N.Local _ := (Row.mat_mem (R a j.1) (R b j.2) j · ·|>.1)
  rw [show NearSectionPair.mat _ _ (f.maps M) = (R b j.2).V.map 𝐞 * (R a j.1).mat (R b j.2) s * (R a j.1).U.map 𝐞 by
    simp only [Row.mat, ← Matrix.mul_assoc, ← Matrix.map_mul, Row.inv, sec_eq _ _ f]; rw [Matrix.mul_assoc, ← Matrix.map_mul, Row.inv, one_mat, NearSectionPair.mat_one],
    Link.on_mul c m ((const _).mul loc) (const _), Link.on_mul c m (const _) loc] at h
  grw [Mx.rk_mul_le_left, Mx.rk_mul_le_right] at h
  have same : Mx.rk ((Sites.inner R).on c m a b s) = Mx.rk (N.on c m ((R a j.1).mat (R b j.2) s)) := congrArg (fun x => Mx.rk (Matrix.map x (c.loc m))) (ι_act R j)
  rw [rk_one R j.1, rk_one R j.2, same, rank, rank]; rw [rank] at h; linarith [(abs_le.1 close.1).2]

variable (M T o) in
def IsGentle : Prop := ∀ e, ∀ ε > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ a b s, a = e ∨ b = e → b = a + θ • 𝐡 → Cvx (a - o).1 → s ∈ Y.all.sec ↑(b - a) → IsUnit s →
  ∀ i, loss M (a + 𝐊 i) (b + 𝐊 i) s ≤ (2 ^ i) ^ 2 * ε

theorem isTied_bot (zero : 0 ∈ Γ) : IsTied (⊥ : GradedSubmodules M) 1 Γ := Ends.isTied_images (ι := Empty) (e := nofun) nofun zero nofun ∅

theorem isGentle (h : IsTaut M) (reg : IsRegular M) (pencils : T.HasPencils) : IsGentle M 0 T := fun e ε p => by
  have each (i : ℕ) : Ends.IsPencil Y (2 ^ i • T.deg (1, 0)) ∧ Ends.IsPencil Y (2 ^ i • T.deg (0, 1)) := by
    have key {v v'} (p : T.HasPencil v) (e : v' = v) (z : 0 ≤ v') : Ends.IsPencil Y (T.deg v') := ⟨T.isConvex z, let ⟨x, δ, _, k, _⟩ := p; ⟨![1, x], δ, e ▸ k⟩⟩
    simp only [← map_nsmul]
    exact (pencils (t := 2 ^ i) (by positivity)).imp (key · (by simp) (by simp [Prod.le_def])) (key · (by simp) (by simp [Prod.le_def]))
  filter_upwards [self_mem_nhdsWithin, (List.finite_toSet [0, T.deg (1, 0)]).eventually_all.2 fun x _ => (List.finite_toSet [0, T.deg (0, 1)]).eventually_all.2 fun y _ =>
    h.eventually_loss (e + x + y) (show 0 < ε / 4 by positivity)] with θ (z : 0 < θ) l a b s side eq x mem unit i
  rw [sub_zero] at x
  have y : Cvx b.1 := eq ▸ x.add (Divisors.smul_mem z.le H.2)
  simp only [add_comm (T.deg (1, 0)), smul_add, ← add_assoc]
  refine (Ends.loss_pow h reg (η := 2 * 2 ^ i * (ε / 4)) (each · |>.1) (x.add (each i).2.1) (y.add (each i).2.1) (fun v m => ?_) i).trans_eq (by ring)
  have : Cvx v.1 := by simp at m; obtain rfl | rfl := m; exacts [(convex P).Convex.zero_mem, by simpa using (each 0).1.1]
  rw [add_right_comm a, add_right_comm b]
  exact Ends.loss_pow h reg (each · |>.2) (x.add this) (y.add this) (fun w n =>
    l v m w n _ _ s (side.imp (congrArg (· + v + w)) (congrArg (· + v + w))) (by rw [eq]; abel) (by simpa using mem) unit) i

namespace IsGentle
variable (h : IsGentle M o T) (taut : IsTaut M)
include h taut

theorem multiple {Q w} (m : IsMultiple w M Q) (t : IsTaut Q) (pos : 0 < w) : IsGentle Q o T := fun e ε p => (h e _ (div_pos p pos)).mono fun _ h a b s x y z mem unit i => by
  specialize h a b s x y z mem unit i
  rw [taut.loss_eq, ← mul_div_assoc, le_div_iff₀ pos] at h; rw [t.loss_eq, m.dim, m.dim, m.reach]; linarith

theorem quot (t : IsTied U k Γ) (zero : 0 ∈ Γ) (fin : Γ.Finite) (far : ∀ e ∈ Γ, Cvx (u + e - o).1) : IsGentle (Y := Y) (GradedSubmodules.quot U) u T := fun c ε p => by
  filter_upwards [fin.eventually_all.2 fun e _ => h (c + e) (ε / (k + 1)) (by positivity)] with θ h a b s side eq x mem unit i
  refine (t.loss_le taut (η := (2 ^ i) ^ 2 * (ε / (k + 1))) zero fun e m => ?_).trans_eq (by field_simp)
  rw [add_right_comm a, add_right_comm b]
  exact h e m _ _ s (side.imp (congrArg (· + e)) (congrArg (· + e))) (by rw [eq]; abel) (convex_add x (far e m)) (by simpa using mem) unit i

end IsGentle

theorem _root_.FormsAsCovers.Summit.Prime.Ends.IsTied.sup (p : IsTied U k Γ) (q : IsTied V l Γ) (zero : 0 ∈ Γ) : IsTied (U ⊔ V) (k + l + 3) Γ := fun a b x r h => by
  have z := h 0 zero; rw [add_zero, add_zero] at z
  have key {N : GradedSubmodules M} {k} (t : IsTied N k Γ) : defect N a b x ≤ r + k * r := by
    refine (Rk.triangle _ (((N.1 b).comap (M.act a b x).hom).map (M.act a b x).hom) _).trans (add_le_add (le_trans ?_ (le_add_self.trans z)) ((Rk.map_le ..).trans (t a b x r h)))
    rw [Submodule.map_comap_eq, Rk.inf_self]; exact Rk.mono le_top (Submodule.map_top _).le
  refine (Rk.triangle _ ((((U ⊔ V).1 a).map (M.act a b x).hom).comap (M.act a b x).hom) _).trans ((add_le_add ((Rk.comap_le ..).trans
    ((Rk.anti_right (Submodule.map_sup ..).ge).trans ((Rk.sup_sup ..).trans (add_le_add (key p) (key q))))) (le_trans ?_ (le_self_add.trans z))).trans_eq (by push_cast; ring))
  rw [Submodule.comap_map_eq, Rk.self_sup]; exact Rk.anti_right bot_le

theorem IsGentle.parts (h : IsGentle M o T) (taut : IsTaut M) (S : Odd M) {ρ σ : Sect Y H} (x : Cvx ρ.e.1) (y : Cvx σ.e.1) :
    IsGentle (Y := Y) (GradedSubmodules.quot (S.ker ρ)) o T ∧ IsGentle (Y := Y) (GradedSubmodules.quot (S.rest ρ σ)) (o + σ.e) T := by
  have ker {Γ} (m : ρ.e ∈ Γ) : IsTied (S.ker ρ) 1 Γ := (isTied_bot (by simpa)).comap _
  refine ⟨h.quot taut (Γ := {0, ρ.e}) (ker (by simp)) (by simp) (by simp) ?_, h.quot taut (Γ := {0, ρ.e, -σ.e}) (k := 2 + 1 + 3) (.sup (by
    simpa using Ends.isTied_images (E := {0, ρ.e, -σ.e}) (fun _ : Unit => S.shift σ) (by simp) (by simp) {()}) (ker (by simp)) (by simp)) (by simp) (by simp) ?_⟩
  · rintro _ (rfl | rfl); exacts [convex_of (convex_nsmul x 0), convex_of x]
  rintro _ (rfl | rfl | rfl); exacts [convex_of y, convex_add x y, convex_of (convex_nsmul x 0)]

theorem Face.isThickFrom [Fintype ι] {Q : ι → Y.Mod H} [∀ j, HasLengths (Q j)] [HasLengths M] (q : Face o U N) {u : ι → Deg H} (h : ∀ j, IsGentle (Q j) (u j) T)
    (far : ∀ j, Cvx (o + c - u j).1) (rows : ∀ a, row U a = ∑ j, dim (Q j) a) : IsThickBeyondDegree q.inner c := by
  have eq a k := ((q.R a k).generates.limit_eq (q.R a k).1.1).symm
  refine Interior.isThickFrom q.R q.taut eq q.size fun e ε p => ?_
  obtain ⟨η, z, small⟩ := exists_pos_mul_lt p (Fintype.card ι)
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 (h · (e + o) η z)] with θ (pos : 0 < θ) h a b side step cv x y
  obtain ⟨s, mem, unit⟩ := Y.exists_central (show Cvx (b - a).1 from sub_eq_of_eq_add' step ▸ Divisors.smul_mem pos.le H.2)
  rw [← eq a x, ← eq b y, ← Sites.rk_one, ← Sites.rk_one]
  refine le_of_tendsto' (((q.tendsto_row x).sub (q.tendsto_row y)).abs.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) fun i => le_trans ?_ small.le
  rw [Function.comp, ← sub_div, abs_div, abs_sq, div_le_iff₀ (by positivity), rows, rows, ← sum_sub_distrib,
    show T.deg (((2 ^ i : ℕ) : ℝ), ((2 ^ i : ℕ) : ℝ)) = 𝐊 i by rw [← map_add, ← map_nsmul]; simp]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ _ fun j _ => (Ends.abs_dim_le (‹∀ j, HasLengths (Q j)› j · |>.1)).trans
    (h j _ _ s (side.imp (congrArg (· + o)) (congrArg (· + o))) (by rw [step]; abel) (convex_add cv (far j)) (by simpa using mem) unit i)).trans_eq (by simp; ring))

end FormsAsCovers.Summit.Prime.Interior
