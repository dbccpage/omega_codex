import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Cells.EqualSubquotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.ScalarRelations

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Inner.Folding
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Ground.Cell (limit)
open Generic (gap koszul)
open scoped ENNReal

local notation "Cvx" => Grand.Limit.IsConvex

variable {B : Ground} {P ν : Type} [Limit.Divisors P] {d N K W m : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν]
  {𝔸 : ν → Window 𝕐 H d} {R Q : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {g : ν → Deg H} {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h}
  {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {c : B.Cell tripleUltrafilter} {X Y Z X₁ Y₁ : c.Sub} {a : Deg H} {C l L ε : ℝ}

section
variable {K₀ K₁ K α β γ : Type} [OpField K₀] [OpField K₁] [OpField K] [Fintype α] [Fintype β] [Fintype γ] {𝓡 : Subring K₀} {n k : ℕ}

theorem rk_le_of_ker {M : Matrix β α K} {T : Matrix γ α K} (l : ∀ v, T *ᵥ v = 0 → M *ᵥ v = 0) : Mx.rk M ≤ Mx.rk T := by
  rw [← ENNReal.ofReal_le_ofReal_iff (Mx.rk_nonneg _), ← Mx.Rk_img, ← Mx.Rk_img, Mx.img, Mx.img, Rk.range_left, Rk.range_left]; exact Rk.anti_right l

set_option maxHeartbeats 800000 in
theorem sandwich (ρ : Strong.Rep K 𝓡) (χ : 𝓡 →+* K₁) {r : ℝ} (pos : 0 ≤ r) (rank : ∀ {i j} (T : Matrix (Fin i) (Fin j) 𝓡), ρ.rank T = .ofReal (r * Mx.rk (T.map χ)) ∧ Mx.rk (T.map χ) ≤ Mx.rk (T.map 𝓡.subtype))
    {P X Y : Matrix (Fin n) (Fin n) 𝓡} {Q E : Matrix (Fin k) (Fin k) 𝓡} {π : Matrix (Fin k) (Fin n) 𝓡} (onto : Mx.rk (Q.map 𝓡.subtype) ≤ Mx.rk (π.map χ)) (p : P * P = P ∧ π * P = π ∧ Q * π = π)
    (e : E * E = E ∧ Q * E = E ∧ E * Q = E) (idem : X * X = X ∧ Y * Y = Y) (x : ∀ v, X.map 𝓡.subtype *ᵥ v = v ↔ P.map 𝓡.subtype *ᵥ v = v ∧ π.map 𝓡.subtype *ᵥ v = 0)
    (y : ∀ v, Y.map 𝓡.subtype *ᵥ v = v ↔ P.map 𝓡.subtype *ᵥ v = v ∧ ((Q - E) * π).map 𝓡.subtype *ᵥ v = 0) :
    letI s (T) := Mx.img (P.map ρ.ψ) ⊓ ρ.fixed T; letI t (T) := Mx.img (P.map ρ.ψ) ⊓ (ρ.fixed T).comap (Mx.lin (π.map ρ.ψ))
    s X ≤ t 0 ∧ s Y ≤ t E ∧ Rk (s Y) (s X) ≤ Rk (s Y) (t 0) ∧ Rk (t E) (t 0) ≤ Rk (s Y) (t 0) := by
  have ext {i} {M T : Matrix (Fin i) (Fin n) 𝓡} (k : ∀ v, M.map 𝓡.subtype *ᵥ v = T.map 𝓡.subtype *ᵥ v) : M = T := Matrix.map_injective 𝓡.subtype_injective (ext_iff_mulVec.2 k)
  have mul {L : Type} [OpField L] (φ : 𝓡 →+* L) {i j l} (M : Matrix (Fin i) (Fin j) 𝓡) (T : Matrix _ (Fin l) 𝓡) v : (M * T).map φ *ᵥ v = M.map φ *ᵥ T.map φ *ᵥ v := by rw [Matrix.map_mul, mulVec_mulVec]
  have x' v := (x _).1 ((mul _ X X v).symm.trans (by rw [idem.1])); have y' v := (y _).1 ((mul _ Y Y v).symm.trans (by rw [idem.2]))
  have step : (1 - E) * π = (Q - E) * π := by simp only [Matrix.sub_mul, Matrix.one_mul, p.2.2]
  have zero : (1 - E : Matrix (Fin k) (Fin k) 𝓡) * π * Y = 0 := ext fun v => by rw [step, mul, (y' v).2]; simp
  have top {i j} (T : Matrix (Fin i) (Fin j) 𝓡) (l : Mx.rk (T.map 𝓡.subtype) ≤ Mx.rk (E.map 𝓡.subtype)) : ρ.rank T ≤ Rk (Mx.img (P.map ρ.ψ) ⊓ ρ.fixed Y) (Mx.img (P.map ρ.ψ) ⊓ (ρ.fixed 0).comap (Mx.lin (π.map ρ.ψ))) := by
    refine le_trans (b := ρ.rank (π * Y)) ?_ ?_
    · have h₁ := Mx.rk_add_le ((π * Y * P).map χ) ((π * ((1 - Y) * P)).map χ)
      rw [← Matrix.map_add _ χ.map_add, show π * Y * P + π * ((1 - Y) * P) = π by simp [sub_mul, Matrix.mul_sub, Matrix.mul_assoc, p.2.1], Matrix.map_mul (L := π * Y), Matrix.map_mul (M := _ * P)] at h₁
      have h₂ : Mx.rk (((1 - Y) * P).map 𝓡.subtype) ≤ Mx.rk (((Q - E) * π).map 𝓡.subtype) := rk_le_of_ker fun v z => by
        rw [mul, Matrix.map_sub _ (map_sub _), sub_mulVec, (y _).2 ⟨by rw [← mul, p.1], by rwa [← mul, Matrix.mul_assoc, p.2.1]⟩]; simp
      have h₃ := Model.rk_frobenius ((1 - E).map 𝓡.subtype) (Q.map 𝓡.subtype) (E.map 𝓡.subtype)
      simp only [← Matrix.map_mul, sub_mul, one_mul, e, sub_self, Matrix.map_zero _ (map_zero _), Mx.rk_zero] at h₃
      grw [Mx.rk_mul_le_left, Mx.rk_mul_le_right (π.map χ), (rank (_ * P)).2, h₂, Matrix.map_mul (M := π), Mx.rk_mul_le_left] at h₁
      rw [(rank T).1, (rank _).1]; gcongr; linarith [(rank T).2]
    rw [Rep.rank, Matrix.map_mul, Mx.lin_mul, Submodule.map_comp, Rk.map_left]
    refine Rk.mono (Submodule.map_le_iff_le_comap.2 fun v m => ⟨⟨Y.map ρ.ψ *ᵥ v, (mul ..).symm.trans ?_⟩, ρ.self_fixed idem.2 m⟩) fun v m => by simpa using (ρ.mem_fixed.1 m.2).2
    rw [show P * Y = Y from ext fun v => (mul ..).trans (y' v).1]; rfl
  refine ⟨inf_le_inf_left _ fun _ => ρ.map_fixed (ext fun v => by rw [sub_zero, Matrix.one_mul, mul, (x' v).2]; simp), inf_le_inf_left _ fun _ => ρ.map_fixed zero, ?_, ?_⟩
  · refine le_trans ?_ (top ((1 - X) * Y) ((rk_le_of_ker (T := (E * π * Y).map 𝓡.subtype) fun v z => ?_).trans (by rw [Matrix.mul_assoc, Matrix.map_mul]; exact Mx.rk_mul_le_left ..)))
    · beta_reduce
      refine (Rk.anti_right (show (Mx.img (P.map ρ.ψ) ⊓ ρ.fixed Y) ⊓ (power ρ.bot _).comap (Mx.lin ((1 - X).map ρ.ψ)) ≤ Mx.img (P.map ρ.ψ) ⊓ ρ.fixed X from fun _ m => ⟨m.1.1, m.1.2.1, m.2⟩)).trans ?_
      rw [Rk.self_inf, ← Rk.map_left, Rep.rank, ← Rk.sup_self (Submodule.map _ (power ρ.top _))]
      exact Rk.mono_left (Submodule.map_le_iff_le_comap.2 fun v m => Submodule.mem_sup.2 ⟨_, ⟨v, m.2.1, rfl⟩, _, ρ.mem_bot (1 - X) m.2.2, by
        simp only [Mx.lin_apply, ← mul, ← add_mulVec, ← Matrix.map_add _ ρ.ψ.map_add, ← mul_add, add_sub_cancel, mul_one]⟩)
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at zero
    rw [mul, Matrix.map_sub _ (map_sub _), sub_mulVec, (x _).2 ⟨(y' v).1, by rwa [← mul, zero]⟩]; simp
  refine le_trans ?_ (top E le_rfl)
  refine (Rk.anti_right (show (Mx.img (P.map ρ.ψ) ⊓ (ρ.fixed E).comap (Mx.lin (π.map ρ.ψ))) ⊓ (power ρ.bot _).comap (Mx.lin (π.map ρ.ψ)) ≤
    Mx.img (P.map ρ.ψ) ⊓ (ρ.fixed 0).comap (Mx.lin (π.map ρ.ψ)) from
    fun _ m => ⟨m.1.1, ρ.mem_fixed.2 ⟨m.1.2.1, by simpa using m.2⟩⟩)).trans ?_
  rw [Rk.self_inf, ← Rk.map_left, Rep.rank, ← Rk.sup_self (Submodule.map _ (power ρ.top _))]
  exact Rk.mono_left (Submodule.map_le_iff_le_comap.2 fun v m => Submodule.mem_sup.2 ⟨_, ⟨_, m.2.1, rfl⟩, _, m.2.2, by
    simp only [Mx.lin_apply]; rw [← add_mulVec, ← Matrix.map_add _ ρ.ψ.map_add]; simp⟩)

theorem proj_iff {n : Deg H → ℕ} {S : Strong.Acts 𝓡 𝕐 n} {C : Weak.Cone K₀ 𝕐 n} (e : S.Gives 𝓡.subtype C) (splits : Splits 𝓡) (q : Cvx a.1) {X : Generic.Part C.module} {T : Matrix α (Fin (n a)) K₀}
    (row : ∀ v, v ∈ X.row a ↔ T *ᵥ C.val q v = 0) (v) : ((Acts.Gives.chart e).proj splits X q).map 𝓡.subtype *ᵥ v = v ↔ C.act a a 1 *ᵥ v = v ∧ T *ᵥ v = 0 := by
  have o := 𝕐.all.one_mem_sub a
  refine Strong.Rep.mem_plain.symm.trans ((SetLike.ext_iff.1 ((Acts.Gives.chart e).fixed_eq splits X q) v).trans ?_)
  rw [show X.row a = (Mx.lin T).ker.comap ((Acts.Gives.chart e).ι q) from Submodule.ext row, Submodule.map_comap_eq, show ((Acts.Gives.chart e).ι q).range = _ from C.range_val q,
    ((saturated_iff_fg.2 (Mx.fg_img _)).inf (show Saturated (Mx.lin T).ker from saturated_bot.comap _)).closure_eq]
  exact and_congr_left' ⟨by rintro ⟨v, rfl⟩; rw [Mx.lin_apply, mulVec_mulVec, C.mul q q q o o, mul_one], (⟨v, ·⟩)⟩

theorem fixed_map (φ : K₁ →+* K₀) {E P : Matrix (Fin n) (Fin n) K₁} {T : Matrix α (Fin n) K₁} (idem : E * E = E ∧ P * P = P ∧ T * P = T) (iff : ∀ v, E *ᵥ v = v ↔ P *ᵥ v = v ∧ T *ᵥ v = 0)
    {v} (fix : P.map φ *ᵥ v = v) : E.map φ *ᵥ v = v ↔ T.map φ *ᵥ v = 0 := by
  obtain ⟨U, reg, -⟩ := Mx.regular T
  have x : T * E = 0 := ext_iff_mulVec.2 fun v => by simpa using ((iff (E *ᵥ v)).1 (by simp [idem])).2
  have y : E * (P * (1 - U * T)) = P * (1 - U * T) := ext_iff_mulVec.2 fun v => (mulVec_mulVec ..).symm.trans ((iff _).2 (by simp [← Matrix.mul_assoc, idem, Matrix.mul_sub, reg]))
  refine ⟨fun k => by rw [← k, mulVec_mulVec, ← Matrix.map_mul, x]; simp, fun k => ?_⟩
  simpa [-mulVec_mulVec, Matrix.map_mul, Matrix.map_sub _ φ.map_sub, ← mulVec_mulVec, sub_mulVec, k, fix] using congrArg (Matrix.map · φ *ᵥ v) y

variable {V : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}

def Matches (Y X Y' X' : Generic.Part V) (a : Deg H) : Prop :=
  X.row a ≤ X'.row a ∧ Y.row a ≤ Y'.row a ∧ Rk (Y.row a) (X.row a) ≤ Rk (Y.row a) (X'.row a) ∧ Rk (Y'.row a) (X'.row a) ≤ Rk (Y.row a) (X'.row a)

theorem Matches.gap {Y X Y' X' : Generic.Part V} (k : Matches Y X Y' X' a) : Rk (Y.row a) (X.row a) = Rk (Y'.row a) (X'.row a) :=
  (k.2.2.1.trans (Rk.mono_left k.2.1)).antisymm (k.2.2.2.trans (Rk.anti_right k.1))

open Robustness.Hodge in
set_option maxHeartbeats 1200000 in
theorem koszul_matches {n : Deg H → ℕ} {C : Weak.Cone K 𝕐 n} {Y X Y' X' : Generic.Part C.module} (𝔹 : RamanujanBound.Axes (𝕐.all.deg H) d)
    (all : ∀ k ≤ d + 1, Cvx (a + k • 𝔹.h).1 ∧ Matches Y X Y' X' (a + k • 𝔹.h)) : koszul 𝔹 (Y.mod X) a = koszul 𝔹 (Y'.mod X') a := by
  have rank {α β : Type} [Fintype α] [Fintype β] {a b : Deg H} {s : α → β → _} (x : α → Cvx a.1 ∧ Matches Y X Y' X' a) (y : β → Cvx b.1 ∧ Matches Y X Y' X' b) (m : ∀ i j, s i j ∈ 𝕐.all.deg H (b - a)) :
      Rk (Generic.matrix (Y.mod X) (fun _ => a) (fun _ => b) s).range ⊥ = Rk (Generic.matrix (Y'.mod X') (fun _ => a) (fun _ => b) s).range ⊥ := by
    have keeps (Z : Generic.Part C.module) : (Submodule.pi .univ fun _ => Z.row a).map (Generic.matrix C.module (fun _ => a) (fun _ => b) s) ≤ .pi .univ fun _ => Z.row b := by
      rintro _ ⟨v, l, rfl⟩ j -; simpa [Generic.matrix] using (Z.row b).sum_mem (t := .univ) fun i _ => Z.keeps (m i j) (l i trivial)
    have one j : Rk (Y.row b ⊓ X'.row b) (X.row b) = 0 := le_zero_iff.1 ((Rk.anti_right inf_le_right).trans (ENNReal.le_of_add_le_add_left (C.ne_top (y j).1 (Y.row b) (Y.row b ⊓ X'.row b))
      (by rw [Rk.add_of_le inf_le_left (inf_le_inf_left (Y.row b) (y j).2.1), Rk.self_inf, Rk.self_inf, add_zero]; exact (y j).2.2.2.1)))
    have two i : Rk (Y'.row a) (Y.row a ⊔ X'.row a) = 0 := le_zero_iff.1 ((Rk.mono_left le_sup_left).trans (ENNReal.le_of_add_le_add_right (C.ne_top (x i).1 (Y.row a ⊔ X'.row a) (X'.row a))
      (by rw [Rk.add_of_le (sup_le_sup_right (x i).2.2.1 (X'.row a)) le_sup_right, Rk.sup_self, Rk.sup_self, zero_add]; exact (x i).2.2.2.2)))
    rw [rank_mod _ _ _ _ m, rank_mod _ _ _ _ m]
    generalize Generic.matrix C.module (fun _ => a) (fun _ => b) s = f at keeps
    refine le_antisymm ((Rk.triangle _ (Submodule.map f (.pi .univ fun _ => Y.row a) ⊓ .pi .univ fun _ => X'.row b) _).trans ?_)
      ((Rk.triangle _ (Submodule.map f (.pi .univ fun _ => Y.row a ⊔ X'.row a)) _).trans ?_)
    · refine (add_le_add ((Rk.self_inf ..).trans_le (Rk.mono_left (Submodule.map_mono (Submodule.pi_mono fun i _ => (x i).2.2.1)))) ?_).trans_eq (add_zero _)
      exact (Rk.mono_left (show Submodule.map f (.pi .univ fun _ => Y.row a) ⊓ .pi .univ (fun _ => X'.row b) ≤ Submodule.pi .univ fun _ : β => Y.row b ⊓ X'.row b from
        fun _ k j n => ⟨keeps Y k.1 j n, k.2 j n⟩)).trans ((Rk.pi ..).trans (sum_eq_zero fun j _ => one j)).le
    refine (add_le_add ((Rk.map_le ..).trans ((Rk.pi ..).trans (sum_eq_zero fun i _ => two i)).le) ((Rk.mono_left ?_).trans
      ((Rk.sup_self ..).trans_le (Rk.anti_right (Submodule.pi_mono fun j _ => (y j).2.1))))).trans_eq (zero_add _)
    rintro _ ⟨v, l, rfl⟩
    choose u x w y e using fun i => Submodule.mem_sup.1 (l i trivial)
    exact Submodule.mem_sup.2 ⟨_, ⟨u, fun i _ => x i, rfl⟩, _, keeps X' ⟨w, fun i _ => y i, rfl⟩, (map_add ..).symm.trans (congrArg f (funext e))⟩
  have good {k : ℤ} {b} (e : b = a + k • 𝔹.h) (T : Idx d k) : Cvx b.1 ∧ Matches Y X Y' X' b := by
    rw [e, ← T.2, natCast_zsmul]; exact all _ ((card_le_univ _).trans (by simp))
  refine Finset.sum_congr rfl fun k i => ?_
  have here := all k (Nat.le_of_lt_succ (mem_range.1 i)); have x := @good (k - 1) (a + k • 𝔹.h - 𝔹.h) (by module); have y := @good (k + 1) (a + k • 𝔹.h + 𝔹.h) (by module)
  generalize a + k • 𝔹.h = b at here x y
  have eq {K : Type} [OpField K] (M : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) i j a b :
      delta 𝔹 M i j a b = Generic.matrix M (fun _ => a) (fun _ => b) fun T U => (RamanujanBound.Koszul.coef 𝔹.cen U.1 T.1).1 := LinearMap.ext fun _ => funext fun _ => by simp [delta_apply, Generic.matrix]
  have sum {K : Type} [OpField K] {V : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (X Y : Generic.Part V) (b) : homol 𝔹 (Y.mod X) k b +
      (Rk (delta 𝔹 (Y.mod X) (k - 1) k (b - 𝔹.h) b).range ⊥ + Rk (delta 𝔹 (Y.mod X) k (k + 1) b (b + 𝔹.h)).range ⊥) = ∑ _ : Idx d k, Rk (Y.row b) (X.row b) := by
    rw [homol, gauge_eq, ← add_assoc, ← bounds, Rk.add_of_le (show bounds 𝔹 (Y.mod X) k b ≤ cycles 𝔹 _ k b by rintro _ ⟨v, rfl⟩; exact delta_delta (sub_add_cancel ..) rfl (sub_add_cancel ..) rfl v) bot_le, Rk.range_left, add_comm, ← gauge_eq (Y.row b), ← Generic.Part.elen_mod_obj]
    have := Rk.pi (fun _ : Idx d k => (⊤ : Submodule Kᵐᵒᵖ ((Y.mod X).obj b))) fun _ => ⊥
    rw [Submodule.pi_top, Submodule.pi_univ_bot] at this
    exact (Rk.add_of_le le_top bot_le).trans this
  have := sum X Y b
  rw [here.2.gap, eq, eq, rank x (fun _ => here) (fun _ _ => (sub_sub_cancel b _).symm ▸ coef_mem ..), rank (fun _ => here) y (fun _ _ => (add_sub_cancel_left b _).symm ▸ coef_mem ..),
    ← eq, ← eq, ← sum] at this
  exact (ENNReal.add_left_inj (ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun _ _ => C.ne_top here.1 _ _) (le_add_self.trans (sum X' Y' b).le))).1 this

end

namespace Term
variable (S : F.Term p R f Θ W) (O : CellChoice f c) {T U : Set Site} (Λ : SheafLayout (B.rows ∪ T) U (R.twist S.cv)) {z : Op A.L} {Z' : c.Sub} (u : c.IsSub U Z) (u' : c.IsSub U Z') (le : Z ≤ Z')

theorem exists_lift {α β : Type} {M : Matrix α β (Op A.L)} (k : ∀ i j, B.IsLocal (A.ι (M i j)) ∧ Lies B.rows (M i j)) :
    ∃ M' : Matrix α β h.ring, M'.map h.ring.subtype = M.map A.ι ∧ M'.map (moved h Λ.first) = M' ∧ M'.map ((O.φ m).comp (Λ.ψ h c m)) = look m Q O M :=
  have e i j : moved h Λ.first ⟨_, (k i j).1⟩ = ⟨_, (k i j).1⟩ := Subtype.ext (Λ.first_self (A.ι.lies_iff.2 ((k i j).2.mono fun _ n => .inl (.inl n))))
  ⟨.of fun i j => ⟨_, (k i j).1⟩, rfl, Matrix.ext e, Matrix.ext fun i j => congrArg (O.φ m) <|
    have l := Weak.lies_of_spare (B.countable.mono Set.subset_union_left) fun g f => ((k i j).1.loc_smul (c := c) (m := m) g).symm.trans (congrArg (c.loc m) ((A.ι.lies_iff.2 (k i j).2).fixed f))
    (congrArg (QuaternionForms.move Λ.back <| h.loc c m ·) (e i j)).trans ((Λ.back_eq (l.mono (Set.union_subset_union_right _ (Set.image_mono fun _ n ⟨_, e⟩ => (Λ.off _).1 (.inl (e ▸ n)))))).trans (Q.hide_eq l).symm)⟩

theorem dvd_proj {q : Op (c.Λ m).L} (i : q * q = q) (r : q.range = X m) (k : FormsAsCovers.Tuples.Keeps q (Z m) ∧ FormsAsCovers.Tuples.Keeps q (Z' m)) (le : Z ≤ Z') {K : Type} [Ring K] (φ : Op (c.Λ m).L →+* K) (t) :
    φ (proj (Z ⊔ X ⊓ Z') m) ∣ t ↔ φ (Layout.edge m u') ∣ t ∧ φ (Layout.edge m u) ∣ φ (1 - q) * t := by
  obtain ⟨⟨i₁, r₁, -⟩, ⟨i₂, r₂, -⟩, i₃, r₃⟩ := And.intro (Layout.edge_spec m u) (And.intro (Layout.edge_spec m u') (proj_spec (Z ⊔ X ⊓ Z') m))
  have rest : FormsAsCovers.Tuples.img (1 - q) (Z m) ≤ Z m := by
    obtain ⟨t, e⟩ := dvd_of_le (e := q * Layout.edge m u) i₁ (by rw [← FormsAsCovers.Tuples.img_range, r₁]; exact k.1)
    rw [← r₁, FormsAsCovers.Tuples.img_range, one_sub_mul, e, ← mul_one_sub, ← FormsAsCovers.Tuples.img_range]; exact FormsAsCovers.Tuples.img_le_range ..
  have go {x y z : Op (c.Λ m).L} (l : z ∣ x * y) (k : φ y ∣ t) : φ z ∣ φ x * t := (map_dvd φ l).trans (by rw [_root_.map_mul]; exact mul_dvd_mul_left _ k)
  refine ⟨fun l => ⟨(map_dvd φ (dvd_of_le i₂ (by rw [r₂, r₃]; exact sup_le (le m) inf_le_right))).trans l, go (dvd_of_le i₁ ?_) l⟩, fun l => ?_⟩
  · rw [← FormsAsCovers.Tuples.img_range, r₃, r₁]
    refine FormsAsCovers.Tuples.img_le_iff.2 (sup_le (FormsAsCovers.Tuples.img_le_iff.1 rest) (inf_le_left.trans (FormsAsCovers.Tuples.img_le_iff.1 ?_)))
    rw [← r, FormsAsCovers.Tuples.img_range, one_sub_mul, i]; simp
  refine (dvd_add (go (x := q) (dvd_of_le i₃ ?_) l.1) ((map_dvd φ (dvd_of_le i₃ (by rw [r₁, r₃]; exact le_sup_left))).trans l.2)).trans (dvd_of_eq (by simp [sub_mul]))
  rw [← FormsAsCovers.Tuples.img_range, r₂, r₃]; exact le_sup_of_le_right (le_inf (r ▸ FormsAsCovers.Tuples.img_le_range ..) k.2)

end Term

end FormsAsCovers.Summit.Prime.Inner.Folding
