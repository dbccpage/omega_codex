import Gln.GaussianModel.Varieties.Contraction.Rounding.OperatorRing
import Gln.GaussianModel.Varieties.Contraction.Rounding.Weight
import Gln.GaussianModel.Varieties.Contraction.CurveKernel

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Contract.Layout
open CategoryTheory RamanujanBound Function Finset Toric Local.Value
open Round (Ranks Weight Values)
open Jets (rlen)

variable {A Λ : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {G : Local A} [Ring Λ] {S : Blocks} [Nonempty S.ι]
  (L : Layout S G) [L.Divisible] (X : Variety A) [e : Embedded X S] (w : ℕ)

instance : Central (0 : G.O) := ⟨by simp, by simp, by simp⟩

abbrev Window := (L.toric X).graded.Window w

abbrev Arrow (a b : Fin (w + S.width + 2)) := (L.toric X).line (twists S.width w) a ⟶ (L.toric X).line (twists S.width w) b

variable {L X w} {k : ∀ i, G.Ω i → G.Ω i → X.A} {m n : ℤ} {x y : L.Ops X}

theorem gen_mem (h : Large (L.whole X n) k) : L.gen X k ∈ (L.toric X).deg n := cast_mem (T := L.toric X) (Ops.Deg.gen (c := 0) (d := 0 + n) (by rwa [between_add]))

structure Linked (M : G.Mod Λ (L.integral X)) (act : ∀ a b, L.Arrow X w a b →+ Module.End Λ M) : Prop where
  op {a o} (h) : act a a (arrow (x := L.ofOp X o) h) = M.op o
  gen : ∀ {a b k} (h), Large (L.whole X (b.1 - a.1)) k → act a b (arrow (x := L.gen X k) h) = M.act k

variable [BigLength Λ]

def Presents (ρ : Ranks (L.Window X w)) (M : G.Mod Λ (L.integral X)) (N : ℤ → Submodule Λ M) : Prop := ∃ act, Linked M act ∧
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → _) (b : κ → _) (f : ∀ i j, L.Arrow X w (a i) (b j)),
    ρ ⟨_, _, f⟩ = rlen Λ ((Submodule.pi .univ fun i => N (a i).1).map (block fun j i => act _ _ (f i j)))

namespace Presents
variable {ρ : Ranks (L.Window X w)} {M : G.Mod Λ (L.integral X)} {N : ℤ → Submodule Λ M} (h : Presents ρ M N)
include h

theorem op (a o k) : ρ (.of (arrow (T := L.toric X) (a := a) (b := a) (x := L.ofOp X o) k)) = rlen Λ ((N a.1).map (M.op o)) := by
  obtain ⟨act, l, h⟩ := h
  have c N : Coords (ι := Unit) (fun _ => .id) (fun _ => .id) N (N : Submodule Λ M) := ⟨fun _ _ => id, fun _ _ => id, by simp⟩
  rw [← (c _).rank (c ⊤) fun _ _ => trivial, ← l.op k]; exact h ..

theorem len (a) : ρ (.of (𝟙 ((L.toric X).line _ a))) = rlen Λ (N a.1) := by
  have := h.op a 1 (cast_mem (T := L.toric X) (.op _))
  rw [map_one M.op, Module.End.one_eq_id, Submodule.map_id] at this
  simpa only [map_one (L.ofOp X)] using! this

theorem size : (L.toric X).graded.size w ρ = ∑ a ∈ range (w + S.width + 2), rlen Λ (N a) := by rw [sum_range]; exact (_root_.sum_apply ..).trans (sum_congr rfl fun a _ => h.len a)

theorem defect [∀ a, FinLen Λ (N a)] : (L.toric X).graded.defect w ρ = ∑ a ∈ range (w + 1), L.degreeDefect X M N a := by
  have ⟨act, l, k⟩ := h
  rw [sum_range]; refine (_root_.sum_apply ..).trans (sum_congr rfl fun a _ => ?_)
  rw [degreeDefect, eq_defect (N' := N) (g' := a.1) (by simp), Contract.defect, realLength_pi, ← block_koszul act (a := Round.Graded.term a) (x := L.axes X M) fun U j m => ?_]
  · rw [Round.Mat.homology, _root_.sub_apply, _root_.sum_apply]
    exact congrArg₂ (· - 2 * ·) (sum_congr rfl fun U _ => h.len (Round.Graded.term a U))
      (k (Round.Graded.term a) (Round.Graded.term a) (Round.Graded.koszul (B := (L.toric X).graded) _ (L.toric X).unit _).entry)
  rw [axis_eq (by simp [twists, ← card_erase_add_one m])]
  simp only [toric_axis, root, NNRat.cast_one, one_mul, Nat.ceil_natCast]
  exact l.gen _ (Entries.diagonal fun i => by simpa [whole, ← card_erase_add_one m] using L.axis_mem X j i).large

theorem of_le {N' : ℤ → _} [∀ a, FinLen Λ (N a)] (le : N' ≤ N) (e : ∀ a : Fin (w + S.width + 2), rlen Λ (N' a.1) = rlen Λ (N a.1)) : Presents ρ M N' :=
  h.imp fun act h => ⟨h.1, fun a b f => (h.2 a b f).trans <| by
    have := fun a => finLen_of_le (le a)
    have l := Submodule.pi_mono (s := .univ) fun i _ => le (a i).1
    have := Fibre.rlen_map_sub_rlen_map_le (block fun j i => act _ _ (f i j)) l
    simp only [realLength_pi, e, sub_self, sub_nonpos] at this
    exact this.antisymm (realLength_mono (Submodule.map_mono l))⟩

end Presents

theorem presents_rep (M : G.Mod Λ (e.bounds L.u)) (N : ℤ → Submodule Λ M) : Presents ((L.toric X).ranks (twists _ w) (rep M) (N ·.1)) (L.weak X M 1) N :=
  ⟨actOf (rep M), ⟨fun _ => rep_op .., fun _ => rep_gen M (L.adm_whole ..)⟩, fun {ι κ} _ _ a b f =>
    rlen_map_eq_of_comp_eq (i := (LinearMap.proj (φ := fun _ => M) ()).compLeft ι) (j := (LinearMap.proj (φ := fun _ => M) ()).compLeft κ) (fun _ _ e => funext₂ fun j _ => congrFun e j)
      (LinearMap.ext fun s => funext fun j => by simp; exact sum_congr rfl fun _ _ => (on_apply ..).trans (Fintype.sum_unique (ι := Unit) _))
      <| le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ m i k => (m i k).1 () k)
        fun s m => ⟨fun i _ => s i, fun i k => ⟨fun _ _ => m i k, funext fun _ => (on_apply ..).trans (by simp)⟩, rfl⟩⟩

variable {v : Values} (F : L.Window X w ⥤ v.C) [F.Additive]

open Classical in
def onLine (a b : Fin (w + S.width + 2)) (x : L.Ops X) : (F.obj ((L.toric X).line _ a)).obj →ₗ[v.R] (F.obj ((L.toric X).line _ b)).obj :=
  if h : _ then lin (F.map (arrow (x := x) h)) else 0

def total (n : ℤ) (x : L.Ops X) : Module.End v.R (∀ a, (F.obj ((L.toric X).line _ a)).obj) := .pi fun b => ∑ a, if b.1 - a.1 = n then onLine F a b x ∘ₗ .proj a else 0

theorem between_mem {a b : Fin (w + S.width + 2)} (h : x ∈ (L.toric X).deg n) (q : b.1 - a.1 = n) : x ∈ (L.toric X).deg (twists _ w b - twists _ w a) := cast_mem h (by simp [← q])

theorem total_eq {a b} (h : x ∈ (L.toric X).deg n) (q) (s) : total F n x s b = lin (F.map (arrow (between_mem (a := a) h q))) (s a) :=
  (LinearMap.sum_apply ..).trans ((Fintype.sum_eq_single a fun c k => by rw [if_neg (by omega)]; rfl).trans (by rw [if_pos q, onLine, dif_pos]; rfl))

theorem total_zero {b : Fin (w + S.width + 2)} (h : ¬∃ a : Fin (w + S.width + 2), b.1 - a.1 = n) (s) : total F n x s b = 0 :=
  (LinearMap.sum_apply ..).trans (sum_eq_zero fun a _ => by rw [if_neg (h ⟨a, ·⟩)]; rfl)

theorem total_add (h : x ∈ (L.toric X).deg n) (k : y ∈ (L.toric X).deg n) : total F n (x + y) = total F n x + total F n y := LinearMap.ext fun s => funext fun b => by
  obtain ⟨a, q⟩ | q := em (∃ a : Fin (w + S.width + 2), b.1 - a.1 = n)
  · rw [LinearMap.add_apply, Pi.add_apply, total_eq F h q, total_eq F k q, total_eq F (add_mem h k) q]
    exact congrArg (lin · (s a)) (F.map_add (f := arrow (between_mem h q)) (g := arrow (between_mem k q)))
  · simp [total_zero F q]

@[simp] theorem total_nought : total F n 0 = 0 := by simpa using total_add F (n := n) (zero_mem _) (zero_mem _)

theorem total_mul (h : x ∈ (L.toric X).deg m) (k : y ∈ (L.toric X).deg n) : total F (n + m) (y * x) = total F n y * total F m x := by
  have neg {x} {n : ℤ} (h : x ∈ (L.toric X).deg n) (l : n < 0) : x = 0 := eq_zero_of_neg (c := 0) (d := n) (by rwa [sub_zero]) (mod_cast l)
  obtain p | p := lt_or_ge m 0; · simp [neg h p]
  obtain r | r := lt_or_ge n 0; · simp [neg k r]
  refine LinearMap.ext fun s => funext fun c => ?_
  rw [Module.End.mul_apply]
  obtain ⟨b, q⟩ | q := em (∃ b : Fin (w + S.width + 2), c.1 - b.1 = n)
  · obtain ⟨a, u⟩ | u := em (∃ a : Fin (w + S.width + 2), b.1 - a.1 = m)
    · rw [total_eq F k q, total_eq F h u, total_eq F (a := a) (cast_mem ((L.toric X).mul_mem h k) (by simp [add_comm])) (by omega), ← lin_comp]
      exact congrArg (fun f => lin (F.map f) _) (free_ext fun _ _ => (entry_through ((L.toric X).elt x) ((L.toric X).elt y) ..).symm)
    · rw [total_eq F k q, total_zero F u, map_zero, total_zero F fun ⟨a, _⟩ => u ⟨a, by omega⟩]
  · rw [total_zero F q, total_zero F fun ⟨a, _⟩ => q ⟨⟨c - n.toNat, by omega⟩, by simp; omega⟩]

theorem total_gen (h : Large (L.whole X n) k) : total F (Classical.epsilon fun n => Large (L.whole X n) k) (L.gen X k) = total F n (L.gen X k) := by
  have l := Classical.epsilon_spec (p := fun n => Large (L.whole X n) k) ⟨n, h⟩
  generalize (Classical.epsilon fun n => Large (L.whole X n) k) = m at l
  obtain rfl | ne := eq_or_ne m n; · rfl
  have mem {n} : Large (L.whole X n) k → ∀ i x y, k i x y ∈ L.whole X n i := fun ⟨_, _, _, m, q⟩ i x y => by
    rw [← q, Frame.ker]; split; exacts [m .., zero_mem _]
  have j := Classical.arbitrary S.ι
  rw [show k = (.one : G.Frame).ker 0 from funext₃ fun i x y => .trans (by_contra fun z => ne ?_) (ite_self 0).symm, gen_zero, total_nought, total_nought]
  have := DirectSum.degree_eq_of_mem_mem X.deg (mem l i x y) (mem h i x y) z
  simpa [Embedded.unit, (L.pos i j).ne'] using congrArg (e.degree.symm · j) this

def ofFunctor (F : L.Window X w ⥤ v.C) [F.Additive] : G.Mod v.R (L.integral X) :=
  have op o : L.ofOp X o ∈ (L.toric X).deg (0 : ℤ) := .op o
  { carrier := ∀ a, (F.obj ((L.toric X).line _ a)).obj
    op := .mk' ⟨⟨fun o => total F 0 (L.ofOp X o), LinearMap.ext fun s => funext fun a => by
      rw [map_one, total_eq F (n := 0) (L.toric X).one_mem (sub_self _)]; exact congrArg (lin · (s a)) (F.map_id _)⟩,
      fun _ _ => (congrArg _ (map_mul ..)).trans (total_mul F (op _) (op _))⟩ fun _ _ => (congrArg _ (map_add ..)).trans (total_add F (op _) (op _))
    act k := total F (Classical.epsilon fun n => Large (L.whole X n) k) (L.gen X k)
    act_add := @fun 𝔣 _ _ x y ⟨n, l⟩ h k => by
      replace h := h.mono l; replace k := k.mono l
      rw [total_gen F h.large, total_gen F k.large, total_gen F (Entries.large (m := x + y) fun i p q => add_mem (h i p q) (k i p q)), ← total_add F (gen_mem h.large) (gen_mem k.large)]
      exact congrArg _ (by simpa using LinearMap.congr_fun ((L.self X).act_add (L.adm_whole X n) h k) 1)
    act_mul := @fun 𝔣 _ _ _ x y ⟨n, l⟩ ⟨m, l'⟩ h k => by
      replace h := h.mono l; replace k := k.mono l'
      rw [total_gen F h.large, total_gen F k.large, ← total_mul F (gen_mem k.large) (gen_mem h.large),
        total_gen F (n := n + m) ((h.mul k).mono fun i => Submodule.mul_le.2 fun _ a _ b => X.mul_mem a b (add_smul ..).symm).large]
      exact congrArg _ (by simpa using LinearMap.congr_fun ((L.self X).act_mul (L.adm_whole X n) (L.adm_whole X m) h k) 1)
    act_scalar x := (total_gen F (n := 0) ((Entries.scalar x).mono fun _ => Submodule.one_le.2 (by simpa [whole] using X.one_mem)).large).trans
      (congrArg _ (by simpa using LinearMap.congr_fun ((L.self X).act_scalar x) 1))
    act_shift := @fun 𝔣 _ _ x ⟨n, l⟩ h o => by
      replace h := h.mono l
      rw [total_gen F h.large]
      refine LinearMap.congr_fun (?_ : total F n (L.gen X (𝔣.ker x)) * total F 0 (L.ofOp X (𝔣.shift o)) = total F 0 (L.ofOp X (𝔣.shift o)) * total F n (L.gen X (𝔣.ker x)))
      rw [← total_mul F (op _) (gen_mem h.large), ← total_mul F (gen_mem h.large) (op _), add_comm n]
      exact congrArg _ (by simpa using (L.self X).act_shift (L.adm_whole X n) h o 1) }

set_option maxHeartbeats 400000 in
theorem exists_module : ∃ (M : G.Mod v.R (L.integral X)) (N act : _) (_ : Shows F act (N ·.1)), L.Sheaf X 0 M N ∧ Linked M act ∧ Presents (Round.ranks F) M N := by
  let N (g : ℤ) : Submodule v.R (ofFunctor F) := Submodule.pi {a | (a.1 : ℤ) ≠ g} fun a => (⊥ : Submodule v.R (F.obj ((L.toric X).line _ a)).obj)
  have mem {a b} (f : L.Arrow X w a b) : entry (V := (L.toric X).unit) (W := (L.toric X).unit) () () f.1 ∈ (L.toric X).deg (b.1 - a.1 : ℤ) := cast_mem (f.2 _ _)
  let act a b : L.Arrow X w a b →+ Module.End v.R (ofFunctor F) := .mk' (fun f => total F (b.1 - a.1) (entry (V := (L.toric X).unit) (W := (L.toric X).unit) () () f.1))
    fun f g => total_add F (mem f) (mem g)
  have maps {x} {n : ℤ} (h : x ∈ (L.toric X).deg n) g s (m : s ∈ N g) : total F n x s ∈ N (g + n) := fun b (k : _ ≠ _) => by
    obtain ⟨a, q⟩ | q := em (∃ a : Fin (w + S.width + 2), b.1 - a.1 = n)
    exacts [(total_eq F h q s).trans ((congrArg _ (m a (show _ ≠ _ by omega))).trans (map_zero _)), total_zero F q s]
  obtain ⟨j, same, other⟩ : ∃ j : ∀ a, (F.obj ((L.toric X).line _ a)).obj →ₗ[v.R] ofFunctor F, (∀ a s, j a s a = s) ∧ ∀ a s, j a s ∈ N a.1 :=
    ⟨.single v.R fun a => (F.obj ((L.toric X).line _ a)).obj, fun _ _ => dif_pos rfl, fun _ _ _ (k : _ ≠ _) => dif_neg (by omega)⟩
  have ext (a : Fin (w + S.width + 2)) {s t} (m : s ∈ N a.1) (n : t ∈ N a.1) (q : s a = t a) : s = t := funext fun b => by
    obtain rfl | k := eq_or_ne b a; exacts [q, (m b (show _ ≠ _ by omega)).trans (n b (show _ ≠ _ by omega)).symm]
  have sh : Shows F act (N ·.1) := ⟨j, fun a s t q => by rw [← same a s, q, same],
    fun a => le_antisymm (Set.range_subset_iff.2 (other a)) fun s m => ⟨s a, ext a (other _ _) m (same ..)⟩,
    fun {a b} f s => ext b (other _ _) (add_sub_cancel (a.1 : ℤ) b.1 ▸ maps (mem f) _ _ (other a s)) ((same ..).trans ((total_eq F (a := a) (mem f) rfl (j a s)).trans (by rw [same]; rfl)).symm)⟩
  have l : Linked (ofFunctor F) act := ⟨fun _ => congrArg (total F · _) (sub_self _), fun _ l => (total_gen F l).symm⟩
  have : FinLen v.R (ofFunctor F) := ⟨(Fibre.moduleLength_pi₂ fun a => (F.obj ((L.toric X).line _ a)).obj).trans_ne (ENNReal.sum_ne_top.2 fun a _ => (F.obj _).2.ne)⟩
  refine ⟨ofFunctor F, N, act, sh, ⟨fun g => ⟨fun o s m => add_zero g ▸ maps (n := 0) (.op o) g s m, by simp, .of_le (moduleLength_submodule_le _)⟩,
    fun g n _ _ _ h s m => Set.mem_of_eq_of_mem (LinearMap.congr_fun (total_gen F h.large) s) (maps (gen_mem h.large) g s m)⟩, l, act, l, fun a b f => ?_⟩
  refine (rank_hom (Round.Mat.map ⟨_, _, f⟩ F) (.piMap fun i => sh.map (a i)) (.piMap fun j => sh.map (b j)) (.piMap fun _ => sh.injective _) (block fun j i => act _ _ (f i j)) fun s => funext fun j =>
    (block_apply ..).trans ((sum_congr rfl fun i _ => (sh.comm ..).symm).trans (map_sum ..).symm)).trans (relLength_eq (congrArg _ ?_))
  exact (SetLike.ext' (Set.range_piMap _)).trans (congrArg (Submodule.pi .univ) (funext fun i => sh.range (a i)))

theorem exists_killed {z : G.O} [Central z] (k : Round.Graded.Kills (B := (L.toric X).graded) ((L.toric X).center (central_op z)) (Round.ranks F)) :
    ∃ (M : G.Mod v.R _) (N : _), L.Sheaf X z M N ∧ Presents (Round.ranks F) M N := by
  obtain ⟨M, N, -, -, h, -, p⟩ := exists_module F
  have := fun a => (h.fine a).fin
  refine ⟨M, (N · ⊓ (M.op z).ker), ⟨fun a => ⟨(h.fine a).whole.inf fun o q (m : _ = _) => (op_comm (Central.comm o) q).trans (by rw [m, map_zero]), fun _ => And.right, inferInstance⟩,
    fun a n 𝔣 _ _ k q m => ⟨h.maps a n k q m.1, ?_⟩⟩, p.of_le (fun _ => inf_le_left) fun a => ?_⟩
  · rw [← Central.shift (z := z) 𝔣] at m ⊢; exact (M.act_shift ⟨n, le_rfl⟩ k z q).symm.trans (by rw [m.2, map_zero])
  · rw [rlen_eq_rlen_inf_ker_add_rlen_map (N _) (M.op z), ← p.op a z (cast_mem (T := L.toric X) (.op _)), k _ _ (hom_ext fun _ _ => (mul_one _).symm), add_zero]

end GaussianVarieties.Contract.Layout
