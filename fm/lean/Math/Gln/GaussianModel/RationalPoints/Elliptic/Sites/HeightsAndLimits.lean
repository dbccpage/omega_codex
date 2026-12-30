import Gln.GaussianModel.RationalPoints.Elliptic.Sites.Independence
import Gln.GaussianModel.RationalPoints.Scalars.ExtensionsAndLimits

noncomputable section
namespace GaussianFoundations.Points
open Lin.Sub Variety Filter Topology
variable {k : Type} [Field k] {ι σ X I : Type} [Finite ι] [Variety k X]

theorem LPoint.exists_of_rel [Ground k] {T : Type*} {L : T → Lin} {L' : Lin} [∀ n, Module k (L n).M] [∀ n, Linear k (L n)] [Module k L'.M] [Linear k L']
    (P : ∀ n, LPoint X (L n)) (R : ∀ {ι : Type} [Finite ι], (∀ n, (L n).Sub ι) → L'.Sub ι → Prop) {W : L'.Sub Unit} {A : Idx X → L'.Sub (Fin 4)}
    (unique : ∀ {ι : Type} [Finite ι] {U} {V V' : L'.Sub ι}, R U V → R U V' → V = V') (bot : ∀ (ι : Type) [Finite ι], R (ι := ι) (fun _ => ⊥) ⊥)
    (inter : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) {U V U' V'}, R U V → R U' V' → R (fun n => U n ⊓ (U' n).scalarComap f) (V ⊓ V'.scalarComap f))
    (image : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) {U V}, R U V → R (fun n => (U n).scalarMap₂ f) (V.scalarMap₂ f))
    (base : ∀ (ι : Type) [Finite ι], R (fun n => (P n).base.pow ι) (W.pow ι)) (l : ∀ j, R (fun n => (P n).lines j) (A j))
    (h : ∀ {ι : Type} [Finite ι] (Φ : Formula k ι (Idx X)), R (fun n => Φ.eval (P n).base (P n).lines) (Φ.eval W A)) :
    ∃ Q : LPoint X L', Q.base = W ∧ ∀ j, Q.lines j = A j := by
  have r {ι : Type} [Finite ι] (E : X → Submodule k (ι → k)) : R (P · E) ((formula E).eval W A) := by simpa only [← eq_eval] using h (formula E)
  refine ⟨⟨W, fun E => (formula E).eval W A, fun n => unique (r _) ?_, unique (r _) ?_, fun f E _ F a b c e => unique (r _) ?_,
    fun f E _ a b e => unique (r _) ?_⟩, rfl, fun j => unique (r _) (l j)⟩
  · simpa only [(P _).junk n] using bot _
  · intros; simpa only [top] using base _
  · simpa only [(P _).inter f a b c e] using inter f (r E) (r F)
  · simpa only [(P _).image f a b e] using image f (r E)

section
variable {L : Lin} [Module k L.M] [Linear k L] [Ranked L]

namespace Formula
variable (Φ : Formula k ι σ) {A B : σ → L.Sub (Fin 4)} {c : ℝ}

theorem exc_eval_le_card_mul (W) (h : ∀ j, exc (A j) (B j) ≤ c) : exc (Φ.eval W A) (Φ.eval W B) ≤ Nat.card Φ.β * c := by
  have := Fintype.ofFinite Φ.β
  grw [eval, eval, excess_scalarMap_le, excess_inf_inf, excess_scalarComap_le, excess_pi₂, h]; simp

theorem dist_le (W) (h : ∀ j, dist (A j) (B j) ≤ c) : dist (Φ.eval W A) (Φ.eval W B) ≤ Nat.card Φ.β * c := by
  have := Fintype.ofFinite Φ.β
  grw [eval, eval, dist_scalarMap_le, dist_inf_inf, dist_kcomap_le, dist_pi, h]; simp

theorem ht_le [Degrees L] [(Neutral : Class L).HasScalars k] (b : ∀ j, Bdl (A j)) (h : ∀ j, ht (A j) ≤ c) : ht (Φ.eval ⊤ A) ≤ Nat.card Φ.β * c := by
  have := Fintype.ofFinite Φ.β
  rw [eval, inf_eq_right.2 (by simp)]
  grw [ht_scalarMap_le _ (by in_class), ht_kcomap_le _ (by in_class), ht_pi fun _ => b _, h]; simp

theorem tendsto {T : Type*} {l : Filter T} {W : T → L.Sub Unit} {A : T → σ → L.Sub (Fin 4)} {W'} (w : Tendsto W l (𝓝 W'))
    (h : ∀ j, Tendsto (A · j) l (𝓝 (B j))) : Tendsto (fun n => Φ.eval (W n) (A n)) l (𝓝 (Φ.eval W' B)) := by
  have c : Continuous fun p : L.Sub Unit × (σ → L.Sub (Fin 4)) => Φ.eval p.1 p.2 := by unfold eval; fun_prop
  simpa only [Function.comp_def] using (c.tendsto (W', B)).comp (w.prodMk_nhds (tendsto_pi_nhds.2 h))

end Formula

variable [Ground k]

theorem LPoint.exists_tendsto {T : Type*} {l : Filter T} [l.NeBot] (P : T → LPoint X L) {W} {A : Idx X → L.Sub (Fin 4)}
    (w : Tendsto (fun n => (P n).base) l (𝓝 W)) (h : ∀ j, Tendsto (fun n => (P n).lines j) l (𝓝 (A j))) :
    ∃ Q : LPoint X L, Q.base = W ∧ ∀ j, Q.lines j = A j :=
  exists_of_rel P (fun U V => Tendsto U l (𝓝 V)) tendsto_nhds_unique (fun _ _ => tendsto_const_nhds)
    (fun f _ _ _ _ a b => a.inf_nhds (((continuous_scalarComap f).tendsto _).comp b)) (fun f _ _ => ((continuous_scalarMap f).tendsto _).comp)
    (fun ι _ => ((show Continuous (Lin.Sub.pow (L := L) ι) by fun_prop).tendsto _).comp w) h fun Φ => Φ.tendsto w h

namespace Point

theorem isClosed_lines : IsClosed (Set.range fun P : Point k L => P line) := IsSeqClosed.isClosed fun A B m t => by
  choose P e using m
  obtain ⟨Q, b, l⟩ := LPoint.exists_tendsto (fun n => (P n).toL) (tendsto_const_nhds (x := ⊤)) fun _ => t.congr fun n => (e n).symm
  have : Q.Full := ⟨b⟩
  exact ⟨Q.toPoint, l ()⟩

theorem tendsto {T : Type*} {l : Filter T} {P : T → Point k L} {Q : Point k L} (h : Tendsto (P · line) l (𝓝 (Q line)))
    (E : M k → Submodule k (ι → k)) : Tendsto (P · E) l (𝓝 (Q E)) := by
  simpa only [← eq_eval] using (formula E).tendsto (tendsto_const_nhds (x := ⊤)) fun _ => h

theorem exists_dist_le (E : M k → Submodule k (ι → k)) : ∃ C ≥ (0 : ℝ), ∀ P Q : Point k L, dist (P E) (Q E) ≤ C * dist (P line) (Q line) :=
  ⟨_, Nat.cast_nonneg _, fun P Q => by rw [P.eq_eval E, Q.eq_eval E]; exact (formula E).dist_le _ fun _ => le_rfl⟩

variable [Degrees L] [(Neutral : Class L).HasScalars k]

theorem Joint.ht_pi_le [Fintype σ] {P : σ → Point k L} (h : Joint P) (b : ∀ j, Bdl (P j line)) (E : (σ → M k) → Submodule k (ι → k)) :
    ht (pi P E) ≤ Nat.card (formula E).β * ∑ j, ht (P j line) :=
  h.pi_eq_eval E ▸ (formula E).ht_le b fun j => Finset.single_le_sum (fun j _ => Degrees.ht_nonneg (b j)) (Finset.mem_univ j)

theorem ht_le {P : Point k L} (b : Bdl (P line)) (E : M k → Submodule k (ι → k)) : ht (P E) ≤ Nat.card (formula E).β * ht (P line) :=
  P.eq_eval E ▸ (formula E).ht_le (fun _ => b) fun _ => le_rfl

variable {K : Class L} [K.HasScalars k] {P Q : Point k L}

omit [(Neutral : Class L).HasScalars k] in
theorem over_iff : P.Over K ↔ K (P line) ∧ Bdl (P line) := ⟨fun h => ⟨h.mem _, h.bdl⟩, fun h => ⟨mem h.1, h.2⟩⟩

theorem Over.smul {A : Type} [SMul A (M k)] (h : P.Over K) (a : A) : (a • P).Over K := ⟨fun _ => smul_mem a (h.mem _), smul_mem a h.bdl⟩
theorem Over.neg (h : P.Over K) : (-P).Over K := ⟨fun _ => neg_mem (h.mem _), neg_mem h.bdl⟩
theorem over_zero : (0 : Point k L).Over K := ⟨fun _ => zero_mem, zero_mem⟩
theorem Over.add (p : P.Over K) (q : Q.Over K) (h : Joint ![P, Q]) : (P + Q).Over K := ⟨fun _ => h.add_mem (p.mem _) (q.mem _), h.add_mem p.bdl q.bdl⟩
theorem Joint.comb_over [Fintype σ] {P : σ → Point k L} (h : Joint P) (o : ∀ j, (P j).Over K) (a) : (comb a P).Over K :=
  ⟨fun _ => h.comb_mem (fun j => (o j).mem _) a, h.comb_mem (fun j => (o j).bdl) a⟩

end Point
end

variable {𝒰 : Ultrafilter I} {L : I → Lin} {c : I → ℝ} {L' : Lin} [∀ n, Ranked (L n)] [∀ n, Degrees (L n)] [Ranked L'] [Degrees L']
  [∀ n, Module k (L n).M] [∀ n, Linear k (L n)] [Module k L'.M] [Linear k L'] {Λ : Limit 𝒰 L c L'} [Λ.KeepsScalars k]

theorem Formula.to_eval (Φ : Formula k ι σ) {W W'} {A : ∀ n, σ → (L n).Sub (Fin 4)} {B} (w : Λ.To W W') (h : ∀ j, Λ.To (A · j) (B j)) :
    Λ.To (fun n => Φ.eval (W n) (A n)) (Φ.eval W' B) := ((w.pow _).inf ((Limit.To.pi fun _ => h _).limit_scalarComap _)).limit_scalarMap _

variable [Ground k]

namespace LPoint
variable {P : ∀ n, LPoint X (L n)} {Q : LPoint X L'}

theorem to_apply (w : Λ.To (fun n => (P n).base) Q.base) (h : ∀ j, Λ.To (fun n => (P n).lines j) (Q.lines j)) (E : X → Submodule k (ι → k)) :
    Λ.To (P · E) (Q E) := by simpa only [← eq_eval] using (formula E).to_eval w h

variable (P) in
theorem exists_to {W} {A : Idx X → L'.Sub (Fin 4)} (w : Λ.To (fun n => (P n).base) W) (h : ∀ j, Λ.To (fun n => (P n).lines j) (A j)) :
    ∃ Q : LPoint X L', Q.base = W ∧ ∀ j, Q.lines j = A j :=
  exists_of_rel P (fun U V => Λ.To U V) Limit.To.unique (fun _ _ => Λ.to_bot) (fun f _ _ _ _ a b => a.inf (b.limit_scalarComap f)) (fun f _ _ a => a.limit_scalarMap f)
    (fun ι _ => w.pow ι) h fun Φ => Φ.to_eval w h

end LPoint

namespace Point
variable {P Q : ∀ n, Point k (L n)} {P' Q' : Point k L'}

theorem exists_to {A} (h : Λ.To (P · line) A) : ∃ P' : Point k L', P' line = A := by
  obtain ⟨Q, b, l⟩ := LPoint.exists_to (fun n => (P n).toL) Λ.to_top fun _ => h
  have : Q.Full := ⟨b⟩
  exact ⟨Q.toPoint, l ()⟩

variable (Λ P) in
def lim : Point k L' := ofLine k (Λ.lim (P · line))

theorem lim_eq (h : Λ.To (P · line) (P' line)) : lim Λ P = P' := by simp [lim, h.lim_eq]
theorem lim_line {A} (h : Λ.To (P · line) A) : lim Λ P line = A := by obtain ⟨P', rfl⟩ := exists_to h; rw [lim_eq h]

theorem to_apply (h : Λ.To (P · line) (P' line)) (E : M k → Submodule k (ι → k)) : Λ.To (P · E) (P' E) :=
  LPoint.to_apply (P := fun n => (P n).toL) (Q := P'.toL) Λ.to_top (fun _ => h) E

theorem to_smul (h : Λ.To (P · line) (P' line)) (a : GaussianInt) : Λ.To (fun n => (a • P n) line) ((a • P') line) := by
  simpa only [smul_apply _ _ .line] using to_apply h _

theorem to_nsmul (h : Λ.To (P · line) (P' line)) (a : ℕ) : Λ.To (fun n => (a • P n) line) ((a • P') line) := by
  simpa only [natCast_smul] using to_smul h a

section
variable {P : ∀ n, σ → Point k (L n)} {P' : σ → Point k L'}

theorem joint_of_to [Finite σ] (J : ∀ n, Joint (P n)) (h : ∀ j, Λ.To (P · j line) (P' j line)) : Joint P' := by
  obtain ⟨R, b, l⟩ := LPoint.exists_to (Λ := Λ) (fun n => pi (P n)) (W := ⊤) (A := fun j => P' j line) (by simpa using Λ.to_top)
    fun j => (h j).congr (.of_forall fun n => ((J n).pi_apply j .line).symm)
  have : R.Full := ⟨b⟩
  obtain rfl : (fun j => R.point (· j)) = P' := funext fun j => ext ((R.point_line).trans (l j))
  exact R.joint_point fun _ => by fun_prop

theorem to_pi [Finite σ] (J : ∀ n, Joint (P n)) (h : ∀ j, Λ.To (P · j line) (P' j line)) (E : (σ → M k) → Submodule k (ι → k)) :
    Λ.To (fun n => pi (P n) E) (pi P' E) := by
  simpa only [(J _).pi_eq_eval, (joint_of_to J h).pi_eq_eval] using (formula E).to_eval Λ.to_top h

theorem to_comb [Fintype σ] (J : ∀ n, Joint (P n)) (h : ∀ j, Λ.To (P · j line) (P' j line)) (a) : Λ.To (fun n => comb a (P n) line) (comb a P' line) := by
  simpa only [comb_apply _ _ .line] using to_pi J h _

end

theorem to_add (J : ∀ n, Joint ![P n, Q n]) (p : Λ.To (P · line) (P' line)) (q : Λ.To (Q · line) (Q' line)) :
    Λ.To (fun n => (P n + Q n) line) ((P' + Q') line) := by
  have h : ∀ j, Λ.To (fun n => ![P n, Q n] j line) (![P', Q'] j line) := Fin.forall_fin_two.2 ⟨p, q⟩
  simpa only [(J _).comb_pair, (joint_of_to J h).comb_pair, one_smul] using to_comb J h ![1, 1]

end Point
end GaussianFoundations.Points
