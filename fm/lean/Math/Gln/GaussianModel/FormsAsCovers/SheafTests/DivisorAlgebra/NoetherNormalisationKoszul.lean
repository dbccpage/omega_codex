import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.GenericCombination
import Gln.GaussianModel.Ramanujan.Variety.Koszul.Complex
import Mathlib.Algebra.Group.ForwardDiff

noncomputable section
namespace FormsAsCovers.Tests.Sec
open Finset RamanujanBound.Koszul
open scoped ENNReal
variable {Λ C M σ : Type} [Ring Λ] [CommRing C] [AddCommGroup M] [Module Λ M] [Module C M] [LinearOrder σ] {N I : ℕ → Submodule Λ M} {f : C} {a j : ℕ}
  {u : σ → C} {c : Finset σ → M} {T : Finset σ}

theorem d_raises (h : ∀ i, Raises N (u i)) (m : ∀ T, c T ∈ N (a + #T)) (T) : d u c T ∈ N (a + #T) :=
  sum_mem fun i l => zsmul_mem (card_erase_add_one l ▸ h i (m _)) _

theorem d_congr {b : Finset σ → M} (h : ∀ U ⊂ T, c U = b U) : d u c T = d u b T := sum_congr rfl fun i m => by rw [h _ (erase_ssubset m)]

def ExactMod (u : σ → C) (N I : ℕ → Submodule Λ M) (j : ℕ) : Prop := ∀ a ≥ j, ∀ c : Finset σ → M, (∀ T, c T ∈ N (a + #T)) →
  (∀ T, d u c T ∈ I (a + #T)) → ∃ b : Finset σ → M, (∀ T, b T ∈ N (a + #T)) ∧ ∀ T, c T - d u b T ∈ I (a + #T)

def Injects (f : C) (N I : ℕ → Submodule Λ M) (j : ℕ) : Prop := ∀ a ≥ j, ∀ v ∈ N a, f • v ∈ I (a + 1) → v ∈ I a

variable [SMulCommClass C Λ M]

theorem ExactMod.mem [Fintype σ] (h : ExactMod u N I j) (rn : ∀ i, Raises N (u i)) (ri : ∀ i, Raises I (u i)) (l : j ≤ a) {v} (m : v ∈ N a)
    (t : ∀ i, v ∈ tors I (u i) a) : v ∈ I a := by
  choose n t using fun i => (ri i).mem_tors.1 (t i)
  clear * - h rn ri l m t
  induction n using WellFoundedLT.induction generalizing a v with | _ n ih =>
  by_cases! z : ∃ i, n i = 0
  · obtain ⟨i, z⟩ := z; simpa [z] using t i
  have one i : u i • v ∈ I (a + 1) := ih (Function.update n i (n i - 1)) (update_lt_self_iff.2 (by grind)) (by omega) (rn i m) fun k => by
    obtain rfl | e := eq_or_ne k i
    · rw [Function.update_self, smul_smul, pow_sub_one_mul (z k), show a + 1 + (n k - 1) = a + n k by grind]; exact t k
    · rw [Function.update_of_ne e, smul_comm, add_right_comm]; exact ri i (t k)
  obtain ⟨b, -, e⟩ := h a l (fun T => if T = ∅ then v else 0) (fun T => by split <;> simp [*]) fun T => sum_mem fun i k => zsmul_mem (by
    rw [← card_erase_add_one k]; dsimp only; split_ifs with e; exacts [e ▸ one i, by simp]) _
  simpa [d_apply] using e ∅

def enlarge (N I : ℕ → Submodule Λ M) (f : C) : ℕ → Submodule Λ M
  | 0 => ⊥
  | a + 1 => I (a + 1) ⊔ (N a).map (mul Λ M f)

theorem mem_enlarge {v} : v ∈ enlarge N I f (a + 1) ↔ ∃ w ∈ N a, v - f • w ∈ I (a + 1) := by
  simp only [enlarge, Submodule.mem_sup, Submodule.mem_map, exists_exists_and_eq_and, ← eq_sub_iff_add_eq]
  exact ⟨fun ⟨_, m, w, n, e⟩ => ⟨w, n, by rwa [e] at m⟩, fun ⟨w, n, m⟩ => ⟨_, m, w, n, rfl⟩⟩

theorem Raises.enlarge {g : C} (n : Raises N g) (i : Raises I g) : Raises (enlarge N I f) g
  | 0, v, e => by simp [show v = 0 from e]
  | _ + 1, _, m => let ⟨_, m, e⟩ := mem_enlarge.1 m; mem_enlarge.2 ⟨_, n m, by rw [smul_comm f, ← smul_sub]; exact i e⟩

theorem ExactMod.enlarge (h : ExactMod u N I j) (rn : ∀ i, Raises N (u i)) (ri : ∀ i, Raises I (u i)) (fn : Raises N f) (fi : Raises I f) (k : Injects f N I j) :
    ExactMod u N (enlarge N I f) (j + 1) := by
  rintro (_ | a) l c m z
  · omega
  simp only [add_right_comm a 1] at m z ⊢
  choose e me z using fun T => mem_enlarge.1 (z T)
  obtain ⟨g, mg, y⟩ := h a (by omega) e me fun T => k _ (by omega) _ (d_raises rn me T) (by
    simpa [add_right_comm] using d_raises (a := a + 1) (c := d u c - f • e) ri (by simpa [add_right_comm] using z) T)
  obtain ⟨b, mb, w⟩ := h (a + 1) (by omega) (c - f • g) (fun T => add_right_comm a .. ▸ sub_mem (m T) (fn (mg T))) fun T => by
    simpa [smul_sub, add_right_comm] using add_mem (z T) (fi (y T))
  simp only [add_right_comm a 1] at mb w
  exact ⟨b, mb, fun T => mem_enlarge.2 ⟨_, mg T, sub_right_comm (c T) .. ▸ w T⟩⟩

theorem exact_of_regular {n : ℕ} {x : ℕ → C} {J : ℕ → ℕ → Submodule Λ M} (zero : J 0 = ⊥) (succ : ∀ j, J (j + 1) = enlarge N (J j) (x j))
    (r : ∀ j, Raises N (x j)) (inj : ∀ j, Injects (x j) N (J j) j) (S : Finset (Fin n)) (low : ∀ i : Fin n, i ∈ S ↔ i < #S) (c : Finset (Fin n) → M)
    (m : ∀ T ⊆ S, c T ∈ N (a + #T)) (z : ∀ T ⊆ S, d (fun i : Fin n => x i) c T = 0) (top : c S ∈ J #S (a + #S)) :
    ∃ b : Finset (Fin n) → M, (∀ T, b T ∈ N (a + #T)) ∧ ∀ T ⊆ S, d (fun i : Fin n => x i) b T = c T := by
  have gen {i j a v} (l : i < j) (m : v ∈ N a) : x i • v ∈ J j (a + 1) := by
    induction l with
    | refl => exact succ i ▸ mem_enlarge.2 ⟨v, m, by simp⟩
    | step _ ih => exact succ _ ▸ mem_enlarge.2 ⟨0, zero_mem _, by simpa⟩
  set u := fun i : Fin n => x i
  replace top := top
  induction S using Finset.induction_on_max generalizing a c with
  | empty => exact ⟨0, by simp, by simpa [zero, eq_comm] using top⟩
  | insert i S lt ih =>
    have out {T} (l : T ⊆ S) : i ∉ T := fun m => (lt i (l m)).false
    have card {T} (l : T ⊆ S) := card_insert_of_notMem (out l)
    have ins {T} (l : T ⊆ S) := d_insert (M := M) u fun j m => lt j (l m)
    rw [card subset_rfl] at low top
    have e : #S = i := le_antisymm (by simpa using card_le_card (t := Iio i) fun j m => mem_Iio.2 (lt j m)) (Nat.le_of_lt_succ ((low i).1 (by simp)))
    replace ih {a} := @ih a fun j => by have := low j; have := lt j; grind
    have m' {T} (l : T ⊆ S) := card l ▸ m _ (insert_subset_insert i l)
    obtain ⟨b, mb, db⟩ := ih c (fun T l => m T (l.trans (subset_insert ..))) (fun T l => z T (l.trans (subset_insert ..))) <|
      inj _ _ (by omega) _ (m S (subset_insert ..)) <| by
        have := congrArg (sign i S • ·) (eq_neg_of_add_eq_zero_left ((ins subset_rfl c).symm.trans (z _ subset_rfl)))
        simp only [smul_smul (sign i S), RamanujanBound.Koszul.sign_mul_self, one_smul, u, ← e] at this
        rw [this]
        exact zsmul_mem (neg_mem (sum_mem fun j l => zsmul_mem (gen (e ▸ lt j l) (card_erase_add_one l ▸ m' (erase_subset ..))) _)) _
    obtain ⟨w, mw, top⟩ := mem_enlarge.1 (succ _ ▸ top)
    let B := Function.update b S (sign i S • w)
    have mB T : B T ∈ N (a + #T) := by
      obtain rfl | n := eq_or_ne T S; exacts [by simpa [B] using zsmul_mem mw _, by simpa [B, n] using mb T]
    let B' U := if i ∈ U then 0 else B U
    have dB {T} (l : T ⊆ S) {B'} (h : ∀ U, i ∉ U → B' U = B U) : d u B' T = c T := .trans
      (d_congr fun U k => (h U (out (k.1.trans l))).trans (Function.update_of_ne (k.trans_subset l).ne ..)) (db T l)
    have dB' {T} (l : T ⊆ S) : d u B' (insert i T) = sign i T • u i • B T := by simp [ins l, B', out l, ← Pi.zero_def]
    obtain ⟨g, mg, dg⟩ := ih (a := a + 1) (fun U => (c - d u B') (insert i U))
      (fun T l => by rw [Pi.sub_apply, dB' l, add_right_comm]; exact sub_mem (m' l) (zsmul_mem (r i (mB T)) _))
      (fun T l => by simpa [dB l (B' := B') (by simp +contextual [B']), z _ (insert_subset_insert i l)] using (ins l (c - d u B')).symm)
      (by simpa [dB' subset_rfl, B, smul_comm (x i), smul_smul (sign i S), RamanujanBound.Koszul.sign_mul_self, add_right_comm a 1, u, e] using top)
    refine ⟨fun U => if i ∈ U then g (U.erase i) else B U, fun U => ?_, fun T l => ?_⟩
    · dsimp only; split_ifs with h
      exacts [by rw [← card_erase_add_one h, ← add_assoc, add_right_comm]; exact mg _, mB U]
    by_cases h : i ∈ T
    · replace l := subset_insert_iff.1 l
      rw [← insert_erase h, ins l, d_congr (b := g) fun U k => by simp [out (k.1.trans l)], dg _ l, Pi.sub_apply, dB' l]; simp
    · exact dB ((subset_insert_iff_of_notMem h).1 l) (by simp +contextual)

variable {k β : Type} [CommRing k] [Algebra k C] [Countable β] [Fintype σ] {V : Submodule k C} {t : ℝ → k}

theorem exists_parameters (many : Pairwise fun x y => IsUnit (t x - t y)) (G : QuaternionForms.Gauge Λ) (closed : ∀ X Y : Submodule Λ M, Y.FG → G X Y = 0 → X ≤ Y)
    {N : β → ℕ → Submodule Λ M} (fg : ∀ b a, (N b a).FG) (fin : ∀ b a, G (N b a) ⊥ ≠ ∞) (r : ∀ b, ∀ f ∈ V, Raises (N b) f) (mu : ∀ i, u i ∈ V)
    (ex : ∀ b, ExactMod u (N b) ⊥ 0) {n : ℕ} (poly : ∀ b, (fwdDiff 1)^[n] (fun a : ℕ => (G (N b a) ⊥).toReal) = 0) :
    ∃ x : Fin n → C, (∀ i, x i ∈ V) ∧ ∀ b, ExactMod x (N b) ⊥ 0 := by
  let Good j (I : β → ℕ → Submodule Λ M) := ∀ b, (∀ f ∈ V, Raises (I b) f) ∧ (∀ a, (I b a).FG ∧ I b a ≤ N b a) ∧ ExactMod u (N b) (I b) j
  have step j I (h : Good j I) : ∃ f ∈ V, ∀ b, Injects f (N b) (I b) j := by
    refine (exists_generic (fun b => (h b).1) many G fin mu univ).imp fun f ⟨m, e⟩ => ⟨m, fun b a l v p q => ?_⟩
    obtain ⟨ri, g, h⟩ := h b
    refine closed (N b a ⊓ tors (I b) f a) _ (g a).1 (nonpos_iff_eq_zero.1 ((G.anti_right ?_).trans ((G.self_inf ..).trans (e b a)).le))
      ⟨p, (ri f m).mem_tors.2 ⟨1, by simpa⟩⟩
    exact fun v ⟨p, q⟩ => h.mem (r b _ <| mu ·) (ri _ <| mu ·) l p.1 (by simpa using q)
  choose! pick mem inj using step
  let J (j : ℕ) : β → ℕ → Submodule Λ M := j.rec ⊥ fun j I b => enlarge (N b) (I b) (pick j I)
  have good j : Good j (J j) := by
    induction j with
    | zero => exact fun b => ⟨by simp +contextual [Raises, J], fun _ => ⟨Submodule.fg_bot, bot_le⟩, ex b⟩
    | succ j ih =>
      intro b
      obtain ⟨ri, g, h⟩ := ih b
      refine ⟨fun f m => (r b f m).enlarge (ri f m), ?_, h.enlarge (r b _ <| mu ·) (ri _ <| mu ·) (r b _ (mem _ _ ih)) (ri _ (mem _ _ ih)) (inj _ _ ih b)⟩
      rintro (_ | a)
      exacts [⟨Submodule.fg_bot, bot_le⟩, ⟨(g _).1.sup ((fg ..).map _), sup_le (g _).2 (Submodule.map_le_iff_le_comap.2 fun _ m => r b _ (mem _ _ ih) m)⟩]
  have ne {b a} {X Y} (l : X ≤ N b a) : G X Y ≠ ∞ := ne_top_of_le_ne_top (fin b a) (G.mono l bot_le)
  have len b j a : (fwdDiff 1)^[j] (fun a : ℕ => (G (N b a) ⊥).toReal) a = (G (N b (a + j)) (J j b (a + j))).toReal := by
    induction j generalizing a with
    | zero => rfl
    | succ j ih =>
      have le := ((good (j + 1) b).2.1 (a + j + 1)).2
      have : G (J (j + 1) b (a + j + 1)) (J j b (a + j + 1)) = G (N b (a + j)) (J j b (a + j)) := by
        refine (G.self_sup ..).trans ?_
        rw [G.map_left, ← G.self_inf, ← G.self_inf _ (J j b (a + j))]
        exact congrArg _ (Submodule.ext fun v => and_congr_right fun m => ⟨inj _ _ (good j) b _ (by omega) v m, fun m => (good j b).1 _ (mem _ _ (good j)) m⟩)
      rw [Function.iterate_succ_apply', fwdDiff, ih, ih, add_right_comm, ← G.add_of_le le (Z := J j b (a + j + 1)) le_sup_left,
        ENNReal.toReal_add (ne le_rfl) (ne le), this, add_sub_cancel_right]; rfl
  refine ⟨fun i => pick i (J i), fun _ => mem _ _ (good _), fun b a _ c m z => ?_⟩
  refine (exact_of_regular (a := a) (x := fun i => pick i (J i)) (J := (J · b)) rfl (fun _ => rfl) (fun _ => r b _ (mem _ _ (good _))) (fun j => inj _ _ (good j) b)
    univ (by simp) c (fun T _ => m T) (fun T _ => z T) ?_).imp fun _ h => ⟨h.1, fun T => by simp [h.2 T]⟩
  refine closed _ _ ((good _ b).2.1 _).1 ?_ (m univ)
  rw [card_fin]
  exact ((ENNReal.toReal_eq_zero_iff _).1 ((len b n a).symm.trans (congrFun (poly b) a))).resolve_right (ne le_rfl)

end FormsAsCovers.Tests.Sec
