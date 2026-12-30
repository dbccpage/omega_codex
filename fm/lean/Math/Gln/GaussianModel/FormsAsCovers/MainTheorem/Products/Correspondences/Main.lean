import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Correspondences.SingleRow

noncomputable section

namespace FormsAsCovers.Summit.Products

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Model.Over Transport.Seeds
open Transport (Ultra IsSpare)
open Rate.Seed (dim dim_mono)
open Tests.Filtration (of_one)

variable {P I ι : Type} [Divisors P] {d n₀ R : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {M' : Y'.Mod H}

namespace Roofs

variable {𝒰 : Ultrafilter I} (L : Ultra n₀ 𝒰 M M') {t a b c f w U T : Deg H} {φ : X.E n₀} {δ : ℝ}

def scaled (g : Shifted M t) (φ : X.E n₀) (U : Deg H) : Shifted M (U + t) := .comp (.central M U (Y.all.cen U ⟨_, scalar_central Y φ⟩)) g

theorem shifted_scaled (g : Shifted M t) (l : ∀ p, X.val n₀ p φ ≤ U.1 p) (e : a + U = c) (x) :
    (shifted L (scaled g φ U)).app a b x = (shifted L g).app c b (mul M' a c (scalar Y' φ) x) := by
  subst e
  have := L.comp (c := b) (fun _ => mul M a (a + U) (scalar Y φ)) fun _ => ModuleCat.ofHom (g.app _ b)
  rw [L.scalar (by rwa [add_sub_cancel_left]), mul, add_sub_cancel_left] at this
  exact congr($this x)

variable (M) in
def idle : M ⟶ M.twist 0 := (Shifted.central M 0 1).toHom

theorem shifted_ofHom_app_eq_id : (Shifted.ofHom (idle M)).app a a = .id := congrArg ModuleCat.Hom.hom ((Axes.one_comp_act M (add_zero a).symm 1).trans (M.act_one a))

theorem shifted_ofHom (g : M ⟶ M.twist t) (e : a + t = b) : (shifted L (.ofHom g)).app a b = (via ((Copy.ofUltra L).hom g) a b).hom := by
  subst e
  rw [via, Copy.ofUltra_app, ← L.one (sub_self (a + t).1).ge]
  exact congrArg ModuleCat.Hom.hom (.trans (by rw [mul, sub_self, of_one]; rfl) (L.comp ..))

def back (B : Submodule Y.Cᵐᵒᵖ (Bool → M.obj T)) (a : Deg H) : Submodule Y.Cᵐᵒᵖ (Bool → M.obj a) := ⨅ s, B.comap ((mul M a T s).hom.compLeft Bool)

theorem u_mul {a : ι → Deg H} (G : Roof M a R) (i u s x) : (G.u i u).app c (mul G.F.M b c s x) = mul M (b + a i) (c + a i) s ((G.u i u).app b x) := by
  rw [map_mul_apply, mul, mul, add_sub_add_right_eq_sub]

theorem le_back {a : ι → Deg H} (G : Roof M a R) {i} (g : Shifted M t) {B : Submodule Y.Cᵐᵒᵖ (Bool → M.obj T)} {Φ : Finset (X.E n₀)}
    (gen : ∀ {V : Submodule Y.Cᵐᵒᵖ (G.F.M.obj (w + U))}, (∀ φ ∈ Φ, ∀ v, mul G.F.M w (w + U) (scalar Y φ) v ∈ V) → ⊤ ≤ V)
    (h : ∀ φ ∈ Φ, ∀ x ∈ G.row i w, (fun c => g.app _ T (mul M _ (w + U + a i) (scalar Y φ) (x c))) ∈ B) (top : w + U + a i + t = T) (e : b + a i + t = c) :
    (G.row i b).map ((g.app _ c).compLeft Bool) ≤ back B c := by
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  refine (Submodule.mem_iInf _).2 fun s => Eq.subst (motive := (· ∈ B)) (funext fun u => ?_)
    (gen (V := B.comap (.pi fun u => g.app (w + U + a i) T ∘ₗ ((G.u i u).app _).hom)) (fun φ m v => ?_) (x := mul G.F.M b _ s x) trivial)
  · exact (congrArg _ (u_mul G i u s x)).trans (shifted_mul g e top ..)
  · exact Eq.subst (motive := (· ∈ B)) (funext fun u => congrArg (g.app _ T) (u_mul G i u _ v).symm) (h φ m _ ⟨v, rfl⟩)

variable [∀ a, IsLat Y.C (M.obj a)]

theorem le_defect (V : Submodule Y.Cᵐᵒᵖ (Bool → M.obj a)) : dim V ⊥ ≤ Model.dim M a + defect V := by
  have : _ ≤ Model.dim M a := dim_mono (le_top (a := V.map (.proj true))) le_rfl
  linarith [defect_eq V]

theorem corank_row {a : ι → Deg H} {g} (reg : Model.Over.IsRegular M) (G : Roof M a R) (i u) (c : Cv g) (low : Cv (w + a i - d • g)) (n : ℕ) (e : w + n • g = b) :
    Model.dim M (b + a i) - dim ((G.row i b).map (.proj u)) ⊥ ≤ (d + 1) ^ n * (Model.dim M (w + a i) - dim ((G.row i w).map (.proj u)) ⊥) := by
  induction n generalizing b with
  | zero => obtain rfl : w = b := by simpa using e
            rw [pow_zero, one_mul]
  | succ n ih =>
    grw [pow_succ', mul_assoc, ← ih rfl]
    refine corank_le reg c (low.add (c.nsmul n)).is (by rw [← e]; module) ?_
    rintro s - _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨_, ⟨_, rfl⟩, u_mul G i u s x⟩

theorem defect_back (reg : Model.Over.IsRegular M) (p : SeparatedConstantPair M R) (ca : Cv a) (cf : Cv f) (cT : Cv (T - a)) (deg : ∀ l ≤ R, ∀ p, X.val n₀ p (l • φ) ≤ f.1 p)
    (thin : loss M T (T + f) 1 ≤ δ) {W : Submodule Y.Cᵐᵒᵖ (Bool → M.obj (T + f))} (graph : defect W ≤ δ) :
    letI B := back (⨅ l : Fin (R + 1), W.comap (p.move T _ (scalar Y (l.1 • φ)) l)) a
    defect B ≤ (d + 1) * (3 * δ) ∧ defect (⨆ l : Fin (R + 1), B.map (p.move a (a + f) (scalar Y (l.1 • φ)) l)) ≤ (d + 1) * δ := by
  generalize e : (⨅ l : Fin (R + 1), W.comap (p.move T _ (scalar Y (l.1 • φ)) l)) = B
  have into {x} (m : x ∈ B) := (Submodule.mem_iInf _).1 (e.ge m)
  refine ⟨(defect_le reg ca cT (V := B) fun s _ => iInf_le _ s).trans ?_, (defect_le reg (ca.add cf) cT.is (V := W) fun s m => iSup_le fun l => ?_).trans (by gcongr)⟩
  · have := (of_loss thin (U := B ⊓ (LinearMap.proj true).ker) (V := W ⊓ (LinearMap.proj true).ker) fun x m =>
      ⟨by simpa only [Fin.val_zero, zero_smul, scalar_zero] using! into m.1 0, (congrArg (mul M T _ 1) m.2).trans (map_zero _)⟩).1
    gcongr; rw [defect] at graph ⊢; linarith [(abs_le.1 (Transport.Seeds.le_reach thin).2.2).2]
  rintro _ ⟨x, h, rfl⟩
  have k (a : Deg H) : scalar Y (l.1 • φ) ∈ Y.all.sec ↑(a + f - a) := sec_congr (scalar_mem Y (deg l l.is_le))
  refine Eq.subst (motive := (· ∈ W)) ((move_mul p (sec_congr m) (k T) x).trans (funext fun c => ?_)) (into ((Submodule.mem_iInf _).1 h s) l)
  rw [commute_scalar]; exact (mul_move p (k a) m x c).symm

end Roofs

open Roofs in
set_option maxHeartbeats 2000000 in
theorem hasRoofs (spare : IsSpare X) (n₀) : HasRoofs X n₀ := fun e η η0 => by
  classical
  obtain ⟨ζ, ζ0, rfl⟩ : ∃ ζ > 0, (3 * (d + 1) + (d + 1) ^ (e * d + 1)) * ζ = η := ⟨η / (3 * (d + 1) + (d + 1) ^ (e * d + 1)), by positivity, by field_simp⟩
  obtain ⟨ε, ε0, εζ, main⟩ := exists_narrow n₀ spare e (e * 2) ζ0
  refine ⟨ε, ε0, fun θ hθ => ?_⟩
  obtain ⟨τ, ⟨τ0, τθ⟩, main⟩ := main θ hθ
  obtain ⟨θ0, θ1⟩ := hθ
  obtain ⟨K, monomials⟩ := exists_monomials n₀ e X (τ := τ / (e + 1)) (by positivity)
  obtain ⟨R, B, RB, main⟩ := main (e * 2 + (e + e) * K)
  refine ⟨R, B, by linarith [R.cast_nonneg (α := ℝ)], fun H h Q f φ deg (fast : Cv _) Y E m m0 thin ι κ _ _ a k nodes links rows => ?_⟩
  obtain ⟨high, rows⟩ := forall_and.1 rows
  obtain ⟨N, π, ext, tidy⟩ := exists_tidy E
  obtain ⟨C, -⟩ := Extends.exists_copy (n₀ := n₀) ext tidy.iso
  have cQ := deg.poly.cv
  have ch : Cv h := (Cv.add deg.le cQ).is
  let l : ι ⊕ κ → Link n₀ N a e Q := Sum.elim (fun i => ⟨i, i, 0, 0, idle N, rfl, by rw [sub_zero]; exact deg.poly, (cQ.nsmul e).add .zero⟩) fun j => { k j with g := C.hom (k j).g }
  choose Φ few le gen using fun j => monomials (w := τ • Q) (l j).poly ((Cv.smul (l j).le (τ / (e + 1))).is (by match_scalars <;> field_simp; ring))
  let D : Diagram (ι × Bool) (ι × Bool ⊕ Σ j, Φ j) N := ⟨Sum.elim id fun j => ((l j.1).src, false), Sum.elim id fun j => ((l j.1).tgt, true),
    Sum.elim 0 fun j => Q - (l j.1).shift + (l j.1).t, Sum.rec (fun _ => .ofHom (idle N)) fun j => scaled (.ofHom (l j.1).g) j.2.1 _⟩
  obtain ⟨Y', E', _, _, L, G, like, rank⟩ := main deg fast (isNice tidy) m m0 thin D (fun i => cond i.2 (a i.1 + Q) (a i.1))
    ⟨Sum.rec (fun _ => add_zero _) fun j => show a _ + (Q - _ + _) = a _ + Q from (add_left_comm ..).trans ((congrArg _ (l j.1).eq).trans (by dsimp only [D, Sum.elim]; abel)), fun i => ⟨.inl i, rfl, rfl, fun _ => shifted_ofHom_app_eq_id⟩⟩
    (by simpa) (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_coe]; grw [few]; simp; gcongr) fun ⟨i, c⟩ => by
      have low : Cv _ := (rows i).1
      cases c <;> dsimp only [cond]; exacts [⟨low, (Cv.add (rows i).2 cQ).is⟩, ⟨(low.add cQ).is, Cv.is (rows i).2⟩]
  let G' : Roof E'.M a R := { G.toRoof with u i := G.u (i, false) }
  refine ⟨Y', E', C.trans (.ofUltra L), G', like, rank, fun g c b => ?_, ?_⟩
  · rw [show ((C.trans (.ofUltra L)).hom g).app b = _ from Copy.ofUltra_app ..]; exact G.comm ..
  have := E.plain.space
  have := E'.plain.space
  replace thin := thin.like (M' := E'.M) deg.ample θ0 like.size like.kernels
  have ca i : Cv (a i) := (Cv.add (rows i).1 (ch.smul θ)).is
  have unit {b} (p : Cv b) (q : Cv (2 • h - b)) : loss E'.M b (b + R • f) 1 ≤ ζ * m := (thin.loss ⟨p, q⟩ ⟨deg.cv.nsmul R, ((fast.smul (1 / 2)).add (deg.cv.smul (B / 2 - R))).is⟩
    (Y'.all.one fun p => by simpa using deg.le_unit 0 R.zero_le p) isUnit_one rfl).trans (by nlinarith)
  let Z i b := back (⨅ l : Fin (R + 1), (G.W (i, true)).comap (G.move (τ • Q + (a i + Q)) _ (scalar Y' (l.1 • φ)) l)) (b + a i)
  have graph i {b} (w : b ∈ window θ Q) := defect_back (T := τ • Q + (a i + Q)) (a := b + a i) E'.regular G.toSeparatedConstantPair ((Cv.add w.1 (cQ.smul θ)).add (ca i)).is (deg.cv.nsmul R)
    (Cv.add w.2 (cQ.smul τ)).is deg.le_unit (unit ((cQ.smul τ).add ((ca i).add cQ)) ((Cv.add (rows i).2 deg.le).add (cQ.smul (1 - τ))).is) (G.graph (i, true))
  have fills i {b} (w : b ∈ window θ Q) c : Model.dim E'.M (b + a i) - dim ((G'.row i b).map (.proj c)) ⊥ ≤ (d + 1) ^ (e * d + 1) * (ζ * m) :=
    (corank_row (g := (e * d + 1 : ℝ)⁻¹ • (b - τ • Q)) (w := τ • Q) E'.regular G' i c (Cv.smul (Cv.add w.1 (cQ.smul (θ - τ))).is _ (by positivity))
      ((((ca i).add (((Cv.add (high i) w.2).add (cQ.smul τ)).nsmul d)).smul (e * d + 1 : ℝ)⁻¹).add (cQ.smul τ) |>.is (by match_scalars <;> field_simp <;> ring)) (e * d + 1)
      (by match_scalars <;> field_simp; ring)).trans (mul_le_mul_of_nonneg_left (sub_le_comm.1 (by exact G.fills (i, false) c)) (by positivity))
  have into j {b b'} (e : b + (l j).shift = b') : (G'.row (l j).src b).map (((shifted L (.ofHom (l j).g)).app _ _).compLeft Bool) ≤ Z (l j).tgt b' :=
    le_back G' _ (gen j G.F.regular) (fun φ m x h => (Submodule.mem_iInf _).2 fun n => by
      simp only [← shifted_scaled L _ (le j φ m) (add_right_comm (τ • Q) (a (l j).src) _)]; exact G.mem (.inr ⟨j, φ, m⟩) n n.is_le x h)
        (by rw [add_assoc, (l j).eq]; abel) (by rw [add_assoc, (l j).eq, ← e]; abel)
  have sub i b : G'.row i b ≤ Z i b := fun x m => into (.inl i) (add_zero b) ⟨x, m, funext fun c => by
    change L.lim (b + a i) (b + a i) (fun _ => ModuleCat.ofHom ((Shifted.ofHom (idle N)).app _ _)) (x c) = _
    rw [shifted_ofHom_app_eq_id]; exact congr($(L.id _) (x c))⟩
  have ζm := mul_pos ζ0 m0
  have dm := mul_nonneg d.cast_nonneg ζm.le
  have : 0 < (d + 1) ^ (e * d + 1) * (ζ * m) := by positivity
  refine fun b w => ⟨fun i => ⟨fun c => ?_, ?_, ?_⟩, fun j w' => ?_⟩
  · rw [← dim]; linarith [fills i w c]
  · have : defect (Z i b) ≤ _ := (graph i w).1
    rw [← dim]; linarith [le_defect (G'.row i b), defect_mono (sub i b)]
  · have : defect (G'.sum i φ f b) ≤ _ := (defect_mono (iSup_mono fun _ => Submodule.map_mono (sub i b))).trans (graph i w).2
    have near := unit (b := b + a i) ((Cv.add w.1 (cQ.smul θ)).add (ca i)).is ((Cv.add (rows i).2 w.2).add ch).is
    rw [← dim]; linarith [le_defect (G'.sum i φ f b), (abs_le.1 (Transport.Seeds.le_reach near).2.2).1]
  have one := into (.inr j) (b := b) rfl
  rw [shifted_ofHom L _ (by rw [add_assoc, Link.eq]; abel)] at one
  have two : defect (Z (k j).tgt _) ≤ _ := (graph (k j).tgt w').1
  refine (dim_mono one le_rfl).trans ((dim_eq_sub (sub (k j).tgt (b + (k j).shift))).trans_le ?_)
  linarith [le_defect (Z (k j).tgt (b + (k j).shift)), fills (k j).tgt w' true, Rate.Seed.dim_map_le (f := .proj true) (Y' := ⊥) bot_le (G'.row (k j).tgt (b + (k j).shift))]

theorem eventually_hasRoofs {P : Type} [Graph.Meets d P] (W : Counted P) :
    ∀ᶠ A in W.models, ∀ n, HasRoofs A.model n ∧ HasRoofs A.model.line n ∧ HasRoofs A.model.line.line n :=
  (Transport.eventually_isSpare W).mono fun _ h n => ⟨hasRoofs h n, hasRoofs h.line n, hasRoofs h.line.line n⟩

end FormsAsCovers.Summit.Products
