import Gln.GaussianModel.RankTwo.SecondReduction.Frames.LargePrime.Subsequences
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.LargePrime.LineCollisions
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Rows.BezoutForProducts
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Exponents

noncomputable section
namespace RankTwoForms.Integers.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Orbits Filter Topology ValuedField Far
open Lattices (G fricke)
open GaussianFoundations.Motives (Qbar)

theorem eventually_of_frequently {S β : Type*} {s : Filter S} [CountableInterFilter s] {l : Filter β} [l.IsCountablyGenerated] {p : β → Prop} {q : S → β → Prop}
    (k : ∃ᶠ x in s, ∀ᶠ n in l, q x n) (h : ∀ n, (∃ᶠ x in s, q x n) → p n) : ∀ᶠ n in l, p n := by
  by_contra! n
  obtain ⟨u, t, n⟩ := exists_seq_forall_of_frequently n
  obtain ⟨x, a, b⟩ := (k.and_eventually (eventually_countable_forall.2 fun j => not_frequently.1 (mt (h _) (n j)))).exists
  exact (t.eventually a).exists.elim b

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] {α κ : Type} [Fintype α] [Finite κ] {S T : Set Site} {n d ε : ℝ}

theorem mirrors_of_subsequenceFilter {X : F.I → G × Qbar → L.Sub Unit} {J : F.I → G → L.Sub κ} {v : Weight G} (c : T.Countable) (p : 0 < d)
    (x : ∀ z : F.Pt, HasLim fun i => X i (z i)) (j : ∀ y, HasLim (J · y)) (cont : Continuous fun y => F.limit.lim (J · y))
    (cont' : ∀ s : F.Subseq, Continuous fun y => s.limit.lim fun i => J (s.idx i) y)
    (h : ∃ᶠ s in F.subsequenceFilter, Mirrors Tᶜ n d ε ⊤ v (fun y => s.limit.lim fun i => J (s.idx i) y) s.far.gauss fun z => s.limit.lim fun i => X (s.idx i) (z i)) :
    Mirrors Tᶜ n d ε ⊤ v (fun y => F.limit.lim (J · y)) F.gauss fun z => F.limit.lim fun i => X i (z i) := by
  simp only [Mirrors, lat_top, twist_ball, add_zero] at h ⊢
  intro θ q M Y oM oY lo i hi tw
  obtain ⟨M', m, oM⟩ := exists_restricts hi c oM
  obtain ⟨Y', y, oY⟩ := exists_restricts (i.trans hi) c oY
  obtain ⟨u, dense⟩ := TopologicalSpace.exists_dense_seq G
  obtain ⟨s, h, ⟨lo', i', hi', tw'⟩, a, b⟩ := (h.and_eventually
    ((((Restricts.ball p.le).le y lo).and ((y.le m i).and (m.le_ball.2.and (m.twist_le y q lo p.le tw)))).and ((Restricts.gauss x p m y).and
      (eventually_countable_forall.2 fun k => (m.pow (κ := κ)).len_sup_ball p (y.pow.sup (.lat (J · (u k)))))))).exists
  have e {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Finite ι] {M Y : K.Mod ι} (lo : ball d ≤ Y) (i : Y ≤ M) (hi : M ≤ ball 0) (A) :
      len M (Y ⊔ lat A ⊔ ball d) = len M (Y ⊔ sub A) := by
    rw [sup_of_le_left (le_sup_of_le_left lo), lat, ← sup_inf_assoc_of_le _ (i.trans hi), len_inf_of_le hi]
  have k {K : Lin} [Tensor K] [ValuedField K] {M Y : K.Mod Unit} (lo : ball d ≤ Y) (i : Y ≤ M) (hi : M ≤ ball 0) (tw : twist θ M ≤ Y) :
      (∀ A, len (M.pow κ) (Y.pow κ ⊔ lat A ⊔ ball d) = len (M.pow κ) (Y.pow κ ⊔ sub A)) ∧ Continuous fun A => len (M.pow κ) (Y.pow κ ⊔ sub A) := by
    have hi : M.pow κ ≤ ball 0 := by rw [← ball_pow]; gcongr
    exact ⟨e (by rw [← ball_pow]; gcongr) (by gcongr) hi, by
      simpa [q.ne'] using (lipschitz_len (Y := Y.pow κ) q (by rw [Lax.map_pow]; gcongr) (by gcongr) hi.within).continuous.mul_const θ⟩
  have k' := k lo' i' hi' tw'
  replace k := k lo i hi tw
  simp only [k.1, k'.1, e lo i hi, e lo' i' hi'] at a b
  replace b := congrFun (dense.equalizer (k'.2.comp' (cont' s)) (k.2.comp' cont) (funext b))
  simpa only [a, b] using h θ q _ _ (oM s) (oY s) lo' i' hi' tw'

variable {Y : Rules W} {p : α → Equiv.Perm Site} (apart : Pairwise fun a b => Disjoint (p a '' Y.sites) (p b '' Y.sites)) (m : α → Member) {Φ : Frame W (.N τ)}

theorem on_product (P) : On (⋃ a, p a '' Y.sites) (Points.Line.product Y p m P) :=
  Class.finsetSup _ fun a _ => On.mono (On.image (Y.on _) _) (Set.subset_iUnion (p · '' Y.sites) a)

theorem on_plain (z) : On (⋃ a, p a '' Y.sites) (Dense.plain F Y p m z) :=
  Class.finsetSup _ fun a _ => On.mono (On.image (F.on_member ..) _) (Set.subset_iUnion (p · '' Y.sites) a)

theorem countable_sites : (⋃ a, p a '' Y.sites).Countable := Set.countable_iUnion fun _ => Y.countable.image _

theorem continuous_plain (k) : Continuous fun g => Dense.plain F Y p m (Dense.collisionPt F g k) :=
  (Dense.IsKernel.plain Y p m).continuous fun i => (fricke, -(intEmb (F.p i).gen * k))

variable (F Y p Φ κ) in
def collisionAt (D : ℕ →₀ ℝ) (g : G) : F.K.Sub κ :=
  F.limit.lim fun i => Φ.collision κ (F.p i) (fun k => Points.Line.product Y p m (far (F.p i) (Dense.collisionPt F g k i))) D

variable (F Y p Φ) in
def SameShares : Prop := ∀ d > 0, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ᶠ k in atTop, ∀ᶠ l in atTop, ∀ᶠ R in atTop,
  Mirrors Φ.sitesᶜ n d ε ⊤ (marks R) (collisionAt F (Fin k) Y p m Φ (evenly n l)) F.gauss (Dense.plain F Y p m)

include apart

theorem plain_eq_lim (F : Far W) [F.Principal] : Dense.plain F Y p m = fun z => F.limit.lim fun i => Points.Line.product Y p m (far (F.p i) (z i)) := funext fun z => by
  have : HasLim fun i => Points.Line.product Y p m (far (F.p i) (z i)) := .of_on countable_sites fun _ => on_product m _
  refine eq_of_le_of_rk_le (Finset.sup_le fun a k => ?_) (F.limit.rk_lim_le (.of_forall fun i => ?_))
  · rw [Far.value, Far.member, ← F.limit.lim_perm]; exact F.limit.lim_le_lim fun _ => Finset.le_sup_of_le k le_rfl
  · linarith [(Dense.isPlain_plain (F := F) (S := ∅) apart (by simp) m).rk_eq z, Points.Line.corank_product Y (m := m) apart (far (F.p i) (z i))]

variable (off : Disjoint Φ.sites (⋃ a, p a '' Y.sites))
include off

theorem relations_prime (P : F.PrimePolys Φ) {D} (z : 0 ≤ D) (l : mass D ≤ Nat.card κ) :
    (fun g => P.row.relations κ (Dense.plain F Y p m <| Dense.collisionPt F g ·) D) = collisionAt F κ Y p m Φ D := funext fun g => by
  rw [plain_eq_lim apart]; exact P.relations_eq countable_sites off (fun _ _ => on_product m _) z l

theorem relations_low [Countable F.I] (P : F.Polys) (e : P.frame = Φ) (unit) {D} (z : 0 ≤ D) (l : mass D ≤ Nat.card κ) :
    (fun g => (P.row 1 unit).relations κ (Dense.plain F Y p m <| Dense.collisionPt F g ·) D) = collisionAt F κ Y p m Φ D := funext fun g => by
  subst e
  rw [plain_eq_lim apart]
  refine relations_eq_lim P.sites_frame.symm (fun k _ z => ?_) countable_sites off (fun _ _ => on_product m _) z l
  rw [Acts.rem, P.isLimit_low.oper ((P.row 1 unit).isMonic_root k z).rem]
  simp only [Row.root, P.row_pt, Pi.one_apply, Int.cast_one, div_one, mul_comm (k : Qbar)]; rfl

theorem sameShares_of_subsequenceFilter (h : ∃ᶠ s in F.subsequenceFilter, SameShares s.far Y p m Φ) : SameShares F Y p m Φ := fun d pos ε e =>
  eventually_of_frequently (h.mono fun _ h => h d pos ε e) fun n h =>
  eventually_of_frequently (h.mono fun _ => (eventually_ge_atTop n).and) fun k h =>
  eventually_of_frequently (h.mono fun _ h => (eventually_gt_atTop 0).and h.2) fun l h' =>
  eventually_of_frequently (h'.mono fun _ => And.right) fun R r => by
  have c (F : Far W) [F.Principal] : Continuous (collisionAt F (Fin k) Y p m Φ (evenly n l)) := by
    obtain ⟨P⟩ : Nonempty (F.PrimePolys Φ) := inferInstance
    rw [← relations_prime apart m off P (evenly_nonneg n l) (by simpa [mass_evenly _ h'.exists.choose_spec.1] using h.exists.choose_spec.1)]
    exact .finset_inf_apply fun j _ => (Lin.Map.continuous_preimage _).comp' (by have := continuous_plain (F := F) (Y := Y) (p := p) m j; fun_prop)
  simp only [plain_eq_lim apart] at r ⊢
  exact mirrors_of_subsequenceFilter (X := fun i z => Points.Line.product Y p m (far (F.p i) z))
    (J := fun i g => Φ.collision (Fin k) (F.p i) (fun k => Points.Line.product Y p m (far (F.p i) (Dense.collisionPt F g k i))) (evenly n l))
    Φ.finite.countable pos (fun _ => .of_on countable_sites fun _ => on_product m _)
    (fun _ => .of_on (Φ.finite.countable.union countable_sites) fun _ => Φ.on_collision (fun _ => on_product m _) (evenly_nonneg n l) _) (c F) (c ·.far) r

end RankTwoForms.Integers.Frames
