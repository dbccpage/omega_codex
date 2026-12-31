import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.MatchedPairSubmodules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.AmpleDegreeAxes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDenominators.SiuInequality

noncomputable section
namespace FormsAsCovers.Summit.Transport.Seeds
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound
open Tests.Filtration (of_mem value_of value_mem of_value)
open Grand.Limit (Divisors IsConvex)
open Rate.Seed (dim dim_mono dim_map dim_map_le dim_pi dim_inf)
open Model.Over (mul mul_mul IsBroad)

variable {P : Type} [Divisors P] {d R J : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b e g g₁ g₂ g₃ γ r : Deg H} {s t ξ ζ ζ' : Y.Ring}
  {w w' U V : P → ℝ}

theorem broad_mul : Y.IsBroad w t → IsConvex U → V + w ≤ U → s ∈ Y.all.sec V → t * s ∈ Y.all.sec U
  | ⟨_, _, a, _, l, k⟩, c, le, m => let ⟨_, h, n, _⟩ := Y.all.params a
    Model.Over.cancel h a c fun i => mul_assoc _ t s ▸ Y.sec_le (fun p => by have := l p; have := le p; dsimp at *; linarith) (Y.all.mul (k _ (n i)) m)

theorem exists_coords (ex : IsExact (Y.all.rich H) ((d + 4 : ℝ) • r) M) (am : IsAmple (Y.all.rich H) g) (dom : Dom (Y.all.rich H) r g) :
    ∃ y : Fin (d + 1) → Y.Ring, (∀ i, y i ∈ Y.all.sec g) ∧ (∀ i {e : Deg H}, ∀ s ∈ Y.all.sec e, Commute (y i) s) ∧
      ∀ {a} (k : ℝ), k ≤ 3 → Dom (Y.all.rich H) (k • r) a → ∀ {v}, (∀ i, mul M a (a + g) (y i) v = 0) → v = 0 := by
  obtain ⟨𝔸, rfl, -, h⟩ := ex am
  refine ⟨fun i => Y.all.value (𝔸.x i), fun i => value_mem (𝔸.mem i), fun i e s m => value_of m ▸ (𝔸.central i _).map _, fun k l n v z => ?_⟩
  exact (h (n.of_le dom.nef (by linarith [d.cast_nonneg (α := ℝ)])) (Dom.of_le (x := k + (d + 1)) dom.nef (n.add (dom.smul (x := d + 1) (by positivity))).congr
    (by linarith))).injective rfl rfl fun i => by simpa only [mul, add_sub_cancel_left, of_value (𝔸.mem i)] using z i

set_option maxHeartbeats 800000 in
theorem Pairs.defect_le [∀ a, IsLat Y.C (M.obj a)] (p : Pairs M a R) (pow : ∀ l ≤ J, ξ ^ l ∈ Y.all.sec g) (ex : IsExact (Y.all.rich H) ((d + 4 : ℝ) • r) M)
    (a₁ : IsAmple (Y.all.rich H) g₁ ∧ Dom (Y.all.rich H) r g₁) (a₂ : IsAmple (Y.all.rich H) g₂ ∧ Dom (Y.all.rich H) r g₂) (a₃ : IsAmple (Y.all.rich H) g₃ ∧ Dom (Y.all.rich H) r g₃)
    (de : Dom (Y.all.rich H) r e) (db : Dom (Y.all.rich H) r (b + γ)) (z : Y.IsBroad w ζ) (z' : Y.IsBroad w' ζ') (u : IsConvex U) (l₁ : (b - a - g).1 + (g₁ + w) ≤ U)
    (l₂ : U ≤ (e - a - g).1) (c₁ : IsConvex (e + g₂ - b).1) (c₂ : IsConvex (b + γ + g₃ + g₁ - e).1) (l₃ : g₃ + w' ≤ (b + γ + g₃ + g₁ - e).1) (m : ζ' * ζ ∈ Y.all.sec γ) :
    defect (p.span ξ J (Y.all.sec ↑(b - a - g)) b) ≤ (d + 1) * defect (p.span ξ J (Y.all.sec U) e) + 2 * (Model.dim M b - Model.reach M b (b + γ) (ζ' * ζ)) := by
  obtain ⟨x, mx, cx, ix⟩ := exists_coords ex a₁.1 a₁.2
  obtain ⟨y, my, cy, iy⟩ := exists_coords ex a₂.1 a₂.2
  obtain ⟨t, mt, -, it⟩ := exists_coords ex a₃.1 a₃.2
  have go j k : y j * (x k * ζ) ∈ Y.all.sec ↑(e + g₂ - b) := mul_assoc _ _ ζ ▸ z.mem c₁
    (fun p => by have := (l₁.trans l₂) p; dsimp at this ⊢; linarith) (Y.all.mul (my j) (mx k))
  let T k := LinearMap.pi fun j => p.move b (e + g₂) (y j * (x k * ζ)) 0
  let ι := LinearMap.pi fun j => p.move e (e + g₂) (y j) 0
  have into k : p.span ξ J (Y.all.sec ↑(b - a - g)) b ≤ ((p.span ξ J (Y.all.sec U) e).map ι).comap (T k) := span_le.2 fun s m l le v n => by
    have i := broad_mul ((IsBroad.of_mem a₁.1.nef (mx k)).mul z) u l₁ m
    refine ⟨_, mem_span i le n, funext fun j => (p.move_move (sec_mul (g := e - a) (Y.sec_le l₂ i) (pow l le)) (sec_congr (b := e + g₂ - e) (my j)) (l := l) 0 v).trans
      (.trans ?_ (p.move_move (sec_mul (g := b - a) m (pow l le)) (go j k) (l := l) 0 v).symm)⟩
    simp only [mul_assoc]
  rw [defect, ← inf_bot_eq (LinearMap.pi T).ker, dim_inf, ← Submodule.comap_bot (.pi T), ← dim_map]
  refine add_le_add (le_trans (dim_mono ?_ Submodule.pi_univ_bot.le)
    ((dim_pi (fun _ : Fin (d + 1) => (p.span ξ J (Y.all.sec U) e ⊓ (LinearMap.proj true).ker).map ι) _).trans_le ?_))
    ((dim_le (p := p) (b' := b + γ) (t := ζ' * ζ) (U' := ⊥) fun v n => funext fun c => ?_).trans_eq (by rw [Rate.Seed.dim_eq_zero le_rfl, zero_add]))
  · rintro _ ⟨v, n, rfl⟩ k -
    obtain ⟨s, i, h⟩ := into k n.1
    exact ⟨s, ⟨i, iy 1 (by simp) de.congr fun j => (congrFun₂ h j true).trans ((congrArg (mul M _ _ _) n.2).trans (map_zero _))⟩, h⟩
  · grw [dim_map_le bot_le]; simp [defect]
  refine it (v := mul M b (b + γ) (ζ' * ζ) (v c)) 1 (by simp) db.congr fun i => ix 2 (by norm_num) (db.add a₃.2).congr fun k => iy 3 le_rfl ((db.add a₃.2).add a₁.2).congr fun j => ?_
  have back := z'.mem c₂ l₃ (mt i)
  have one := sec_mul (g := b + γ + g₃ - b) (mt i) m
  rw [mul_mul (sec_congr m) (sec_congr (mt i)), mul_mul one (sec_congr (mx k)), mul_mul (sec_mul (mx k) one) (sec_congr (my j)), ← mul_assoc (t i), (cx k _ back).left_comm,
    (cy j _ back).left_comm, ← mul_mul (go j k) (sec_congr back)]
  exact (congrArg (mul M _ _ _) (congrFun₃ n.2 k j c)).trans (map_zero _)

end FormsAsCovers.Summit.Transport.Seeds
