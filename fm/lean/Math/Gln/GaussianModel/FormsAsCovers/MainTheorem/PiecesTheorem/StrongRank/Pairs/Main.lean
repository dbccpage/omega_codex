import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Pairs.TwoQuotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Cells.EqualSubquotients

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

open Pairs

theorem exists_siteMap_odd_even (Q : Inner 𝕐 H A) : ∃ G : Site ↪ Site, (∀ t ∈ Set.range odd ∪ even '' B.sites, G t = (exists_back (Q.site.trans even)).choose t) ∧
    (∀ t ∉ even '' (B.sites \ B.rows), G t = odd t) ∧ ∀ t, G t ∈ Set.range odd ∪ even '' (Q.site ⁻¹' B.sites) := by
  classical
  obtain ⟨back, rest⟩ := (exists_back (Q.site.trans even)).choose_spec
  generalize (exists_back (Q.site.trans even)).choose = E at back rest ⊢
  have cases t : E t = odd t ∨ ∃ u, even (Q.site u) = t ∧ E t = even u := (em (t ∈ Set.range (Q.site.trans even))).symm.imp (rest t) (.imp fun u e => ⟨e, e ▸ back u⟩)
  have key s t (e : E s = odd t) : s = t := (cases s).elim (odd.injective <| ·.symm.trans e) fun ⟨_, _, k⟩ => by simp [k] at e
  obtain ⟨G, x, y⟩ : ∃ G : Site ↪ Site, (∀ t ∈ even '' B.sites, G t = E t) ∧ ∀ t ∉ even '' B.sites, G t = odd t :=
    ⟨⟨fun t => if t ∈ even '' B.sites then E t else odd t, fun s t => by
      dsimp only; split_ifs; exacts [(E.injective ·), key s t, (key t s ·.symm |>.symm), (odd.injective ·)]⟩, fun _ m => ite_eq_left m, fun _ m => ite_eq_right m⟩
  refine ⟨G, fun t m => m.elim (by rintro ⟨t, rfl⟩; rw [y _ (by simp), rest _ (by simp)]) (x t), fun t n => (em _).elim (fun m => (x t m).trans (rest t ?_)) (y t), fun t => ?_⟩
  · rintro ⟨u, rfl⟩; exact n ⟨_, ⟨by simpa using m, Q.range_site.le ⟨u, rfl⟩⟩, rfl⟩
  by_cases m : t ∈ even '' B.sites; swap; simp [y t m]
  rw [x t m]; obtain e | ⟨u, rfl, e⟩ := cases t; exacts [by simp [e], by simpa [e] using m]

theorem odd_mod (O : CellChoice f c) {S x} (l : Lies (.range odd ∪ even '' S) x) {g : 𝔖} (fix : ∀ t ∈ S, g t = t) : spare g • O.φ m x = O.φ m x :=
  let _ := O.consts m; ((O.C m).isCopy_into.smul g x).symm.trans (congrArg _ (l.fixed (by rintro _ (⟨t, rfl⟩ | ⟨t, n, rfl⟩); exacts [by simp, by simp [fix t n]])))

theorem exists_relates {ι J : Type} [Fintype ι] [DecidableEq ι] (Q : Inner 𝕐 H A) (O : CellChoice f c) {side} {X Y : ι → c.Sub} {w : J → ι → Op (c.Λ m).L} {U}
    (k : Relates side (fun l => proj (X l) m) (fun l => proj (Y l) m) w U ε) (letters : ∀ j l, Lies (.range odd ∪ even '' B.sites) (w j l))
    (true : ∀ l, ∀ Z ∈ [X l, Y l], ∃ T, Disjoint B.sites T ∧ On (.range odd ∪ even '' (B.rows ∪ T)) (Z m)) :
    ∃ V, Relates side (fun l => O.φ m (od (proj (X l) m))) (fun l => O.φ m (od (proj (Y l) m))) (O.φ m <| Q.hide <| w · ·) V ε ∧ Stays (Q.site ⁻¹' B.sites) V ∧
      V = Robustness.Values.grow ((O.φ m).comp (moveHom (exists_siteMap_odd_even Q).choose)) U := by
  obtain ⟨same, rest, all⟩ := (exists_siteMap_odd_even Q).choose_spec
  generalize (exists_siteMap_odd_even Q).choose = G at same rest all ⊢
  have img l Z (n : Z ∈ [X l, Y l]) : QuaternionForms.img (((O.φ m).comp (moveHom G)) (proj Z m)) = QuaternionForms.img (O.φ m (od (proj Z m))) := by
    obtain ⟨T, far, on⟩ := true l Z n
    obtain ⟨⟨e, i, r, l⟩, j, s⟩ := And.intro (exists_proj on) (proj_spec Z m)
    have eq (ψ : Op (c.Λ m).L →+* (O.𝕋 m).base.C) : QuaternionForms.img (ψ (proj Z m)) = QuaternionForms.img (ψ e) := Submodule.ext fun _ => by
      simp only [QuaternionForms.mem_img]; exact ⟨(map_dvd ψ (dvd_of_le i (s.trans r.symm).le)).trans, (map_dvd ψ (dvd_of_le j (r.trans s.symm).le)).trans⟩
    refine (eq _).trans (.trans (congrArg (QuaternionForms.img <| O.φ m ·) (move_congr l fun t n => rest t ?_)) (eq ((O.φ m).comp od)).symm)
    rintro ⟨t, o, rfl⟩; simp [o.2, Set.disjoint_left.1 far o.1] at n
  obtain ⟨fg, le, total, single, keeps⟩ := k.map ((O.φ m).comp (moveHom G))
  simp only [ideals, apply_ite QuaternionForms.img, fun l => img l (X l) (by simp), fun l => img l (Y l) (by simp)] at le total single
  refine ⟨_, ⟨fg, le, by simpa only [ideals, apply_ite QuaternionForms.img], by simpa only [ideals, apply_ite QuaternionForms.img],
    by simpa only [fun j l => show Q.hide (w j l) = (moveHom G : Op (c.Λ m).L →+* _) (w j l) from (move_congr (letters j l) same).symm] using! keeps⟩, fun g fix => ?_, rfl⟩
  obtain ⟨M, rfl⟩ := Mx.exists_eq_img k.fg
  rw [Robustness.Values.grow_img]
  rintro _ ⟨v, rfl⟩
  have one x : spare g • ((O.φ m).comp (moveHom G)) x = ((O.φ m).comp (moveHom G)) x := odd_mod O ((lies_move G (Nominal.lies x)).mono (Set.image_subset_iff.2 fun t _ => all t)) fix
  exact ⟨spare g • v, funext fun _ => by simp only [Mx.lin_apply, Pi.smul_apply, mulVec, dotProduct, smul_sum, smul_mul', map_apply, one]⟩

theorem mem_col {K : Type} [OpField K] {n} (T : Matrix (Fin n) Unit K) (x : K) (v) : v ∈ Mx.img (T * diagonal fun _ : Unit => x) ↔ ∃ t, x ∣ t ∧ v = T *ᵥ fun _ => t := by
  have e (t : Unit → K) : Mx.lin (T * diagonal fun _ : Unit => x) t = T *ᵥ fun _ => x * t () := by
    rw [Mx.lin_apply, ← mulVec_mulVec]; exact congrArg _ (funext fun _ => mulVec_diagonal ..)
  exact ⟨fun ⟨t, k⟩ => ⟨_, dvd_mul_right .., k.symm.trans (e t)⟩, by rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨fun _ => t, e _⟩⟩

theorem dvd_col {K : Type} [OpField K] {n} {T : Matrix (Fin n) Unit K} {p x : K} (zero : ∀ t, (T *ᵥ fun _ => t) = 0 ↔ p * t = 0) (idem : p * p = p) (keeps : x ∣ p * x) (t) :
    (∃ s, x ∣ s ∧ (T *ᵥ fun _ => t) = T *ᵥ fun _ => s) ↔ x ∣ p * t := by
  have e s : ((T *ᵥ fun _ => t) = T *ᵥ fun _ => s) ↔ p * t = p * s := by rw [← sub_eq_zero, ← mulVec_sub, ← sub_eq_zero (a := p * t), ← mul_sub]; exact zero _
  simp only [e]; exact ⟨fun ⟨s, k, e⟩ => e ▸ keeps.trans (mul_dvd_mul_left _ k), (⟨_, ·, by rw [← mul_assoc, idem]⟩)⟩

namespace Term
variable (S : F.Term p R f Θ W) (O : CellChoice f c) (m)

abbrev summandAmpleRowModule : AmpleRowModule H (O.𝕋 m) (O.χ m) :=
  letI Γ := bed O h (S.ready.twist S.cv).sound m; ⟨((R.twist S.cv).rows h c m).map (O.φ m), Γ.smul, Γ.const, (S.ready.twist S.cv).sound.exists_uniform_strongHallCondition O h m⟩

def val' := (O.exists_of (h := h) (S.ready.twist S.cv).sound m).choose

theorem val'_eq (q : Cvx a.1) : S.val' m O a = (((R.twist S.cv).cone h c m).map (O.φ m)).val q := (O.exists_of (h := h) (S.ready.twist S.cv).sound m).choose_spec.2 a q
set_option maxHeartbeats 400000 in
theorem fg_sub (X) (q : Cvx a.1) : (rowOf (S.sub O X m) q).FG := by
  have := (((R.twist S.cv).cone h c m).map (O.φ m)).isLat q
  obtain ⟨M, e⟩ := Mx.exists_eq_img (saturated_iff_fg.1 (Rk.closed_closure (rowOf (F.parts p X m) (up S.cv q))))
  refine .map _ ((congrArg Submodule.FG ((S.onto O m).row_pull q)).mpr (saturated_iff_fg.1 ((saturated_iff_fg.2 ?_).comap _)))
  rw [rowOf_lower, e, Robustness.Values.grow_img]; exact Mx.fg_img _

abbrev leaf (le : X ≤ Y) : Leaf H (O.𝕋 m) (O.χ m) := ⟨S.summandAmpleRowModule m O, (S.weak O).V m, S.val' m O, (O.exists_of (h := h) (S.ready.twist S.cv).sound m).choose_spec.1, S.sub O X m, S.sub O Y m,
  S.sub_mono O le m, fun g => S.val'_eq m O (Weak.isConvex_of_ample g) ▸ Weak.Cone.val_injective _ _, fun g => by
    have q := Weak.isConvex_of_ample g
    rw [S.val'_eq m O q]; exact List.forall_mem_cons.2 ⟨⟨S.fg_sub m O X q, S.invariant_sub O X m q⟩, List.forall_mem_singleton.2 ⟨S.fg_sub m O Y q, S.invariant_sub O Y m q⟩⟩⟩

variable {S} {i : Finset (Fin (d + 1)) × ν} {u : Deg H} {z : Subring.center 𝕐.Ring}

set_option maxHeartbeats 800000 in
abbrev row (x : S.tuple.IsTrue c X) (y : S.tuple.IsTrue c Y) (le : X ≤ Y) (q : Cvx a.1) (k : p.Mem u z) (e : a + S.o = g i.2 + #i.1 • (𝔸 i.2).h + u) :
    (S.leaf m O le).Row (O.φ m (od (proj X m))) (O.φ m (od (proj Y m))) a :=
  have j : Joins (g i.2 + #i.1 • (𝔸 i.2).h) (a + S.o) fun _ => z.1 := e ▸ Poles.joins k (F.isConvex i)
  letI T := look m Q O (Q.act (g i.2 + #i.1 • (𝔸 i.2).h) (a + S.o) (fun _ => z) * F.col i); letI D := look m Q O (F.row i * F.col i) () ()
  have keeps {X} (x : S.tuple.IsTrue c X) : O.φ m (od (proj X m)) ∣ D * O.φ m (od (proj X m)) :=
    (map_dvd (O.φ m) (kept x (proj_spec X m).1 (proj_spec X m).2 _ (one_mem i))).trans (_root_.map_mul ..).dvd
  have top {X} (x : S.tuple.IsTrue c X) v : v ∈ (S.sub O X m).row a ↔ ∃ t, O.φ m (od (proj X m)) ∣ t ∧ (S.onto O m).app a *ᵥ S.val' m O a v = T *ᵥ fun _ => t := by
    rw [S.val'_eq m O q]; exact (SetLike.ext_iff.1 (row_sub x q k e) v).trans (mem_col T _ _)
  { down := (S.onto O m).app a, col := T, p := D, keeps := ⟨keeps x, keeps y⟩, top := top y
    odd := ⟨fun i j => odd_into O (odd_hide (Q := R) (S.π.isLocal i j (up S.cv q)).1 (A.ι.lies_iff.2 (S.π.isLocal i j (up S.cv q)).2)), fun r s =>
      odd_into O (odd_hide (mul_mem (act_mem (h := h) j) (F.col_mem i) r s).1 (A.ι.lies_iff.2 (((lies_mul (lies_scalar z j) (F.lies_col i)).apply r).apply s)))⟩
    onto := fun t => by
      change ∃ v, _ *ᵥ S.val' m O a v = _
      rw [S.val'_eq m O q]
      exact (range_down (S := S) q).ge (show (T *ᵥ fun _ => t) ∈ _ from ⟨T *ᵥ fun _ => t, by
        rw [Mx.lin_apply, mulVec_mulVec, ← look_mul (act_mem (h := h) (.one j.2)) (mul_mem (act_mem j) (F.col_mem _)), ← Matrix.mul_assoc, Q.mul j (.one j.2), one_mul]⟩)
    bot := fun {v t} eq => (top x v).trans (eq ▸ dvd_col (T := T) (fun t => (look_zero k e).trans (by simp [funext_iff, mulVec, dotProduct, Unique.forall_iff, D])) (by
      simpa [mul_apply, D] using congrFun₂ ((look_mul (O := O) (m := m) (mul_mem (F.row_mem (h := h) i) (F.col_mem i)) (mul_mem (F.row_mem i) (F.col_mem i))).symm.trans
        (congrArg (look m Q O) (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (F.col i), F.col_row, F.one_col] : F.row i * F.col i * (F.row i * F.col i) = F.row i * F.col i))) () ()) (keeps x) t) }

end Term

end FormsAsCovers.Summit.Prime.Inner.Folding
