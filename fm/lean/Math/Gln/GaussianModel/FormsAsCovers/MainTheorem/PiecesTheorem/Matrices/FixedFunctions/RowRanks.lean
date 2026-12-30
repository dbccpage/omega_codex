import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.PolesAvoidCells
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.DivisorAnnihilatesCell
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.GeneratingScalars

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology MulOpposite Model Model.Over NearSectionPair
open Grand.Limit (Divisors)
open Products.Lat (Divides)

local notation "I" => ℕ × ℕ × ℕ

variable {F P α : Type} [OpField F] [Divisors P] [Fintype α] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {a b f o : Deg H} {B : Ground} {A : B.Tame tripleUltrafilter}
  (c : B.Cell tripleUltrafilter) (m : ℕ) {ε : ℝ}

local notation "𝐡" => Tests.Space.polar H

theorem smul_center (g : 𝔖) (z : Subring.center Y.Ring) : g • z.1 = z := funext fun n =>
  let ⟨θ, u, _, e⟩ := OpField.swaps g ∅ (fun _ => z.1 n) Set.countable_empty nofun
  u.mul_left_injective ((e 0).symm.trans (congrFun (Subring.mem_center_iff.1 z.2 fun _ => θ) n))

theorem exists_sum {k l} {x y : α → Matrix (Fin l) (Fin k) F} {V : Matrix (Fin l) (Fin l) F} {U : Matrix (Fin k) (Fin k) F} (e : ∀ j, x j = V * y j * U) :
    ∃ w : α → Matrix (Fin k) (Fin k × α) F, Mx.rk (.of fun i (p : Fin k × α) => x p.2 i p.1) ≤ Mx.rk (∑ j, y j * w j) := by
  classical
  refine ⟨fun j => U * Matrix.of fun i p => if p = (i, j) then (1 : F) else 0, le_trans (le_of_eq (congrArg _ ?_)) (Mx.rk_mul_le_right V _)⟩
  have k (j) (w : Matrix (Fin k) (Fin k × α) F) : V * (y j * (U * w)) = x j * w := by simp only [e, Matrix.mul_assoc]
  refine .trans ?_ ((Matrix.mul_sum ..).trans (Finset.sum_congr rfl fun j _ => k j _)).symm
  ext i ⟨a, b⟩; simp [Matrix.sum_apply, Matrix.mul_apply, ite_and]

variable [Consts Y.C F] [Serves Y.C F] {M : Y.Mod H} {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {N : Sites T A} {n : Deg H → ℕ}
  (R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L (a + o) (n a))

namespace Sites

def size (a b : Deg H) : ℝ := Mx.rk ((inner R).on c m a b 1)

theorem size_eq (k : Grand.Limit.IsConvex a.1) : size c m R a a = Mx.rk (R a k).P := by
  rw [size, rk_on R c m (.one k), (exists_move_eq T.free (1 : I → Y.Ring)).choose_spec, smul_one, sec_one, Link.rk_const]

theorem eventually_thick (h : (inner R).IsThick) (k : Grand.Limit.IsConvex a.1) (p : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ ⦃s : I → Y.Ring⦄, (∀ q, s q ∈ Y.all.sec ↑(θ • 𝐡)) → IsUnit (Y.seq s) →
    Joins a (a + θ • 𝐡) s ∧ size c m R a a ≤ Mx.rk ((inner R).on c m a (a + θ • 𝐡) s) + ε ∧ size c m R (a + θ • 𝐡) (a + θ • 𝐡) ≤ Mx.rk ((inner R).on c m a (a + θ • 𝐡) s) + ε := by
  filter_upwards [self_mem_nhdsWithin, h c a ε p] with θ z h s mem u
  have j : Joins a (a + θ • 𝐡) s := ⟨k, k.add ((convex P).Convex.smul_mem (le_of_lt z) H.2), by rwa [add_sub_cancel_left]⟩
  specialize h m a _ s (.inl rfl) rfl j u
  have x := Mx.rk_mul_le_right ((inner R).on c m a (a + θ • 𝐡) s) ((inner R).on c m a a 1)
  have y := Mx.rk_mul_le_left ((inner R).on c m _ (a + θ • 𝐡) 1) ((inner R).on c m a (a + θ • 𝐡) s)
  rw [Inner.on_mul _ N.splits c m (.one k) j, mul_one] at x; rw [Inner.on_mul _ N.splits c m j (.one j.2), one_mul] at y
  rw [rk_one R k, rk_one R j.2, ← size_eq c m, ← size_eq c m] at h
  unfold size at *; exact ⟨j, by linarith, by linarith⟩

theorem size_le (reg : IsRegular M) {r} {z : Fin (r + 1) → _} {δ : Deg H} (h : Divides Y z f δ) (k : Grand.Limit.IsConvex (a + o - r • f).1) (conv : Grand.Limit.IsConvex f.1)
    (e : a + f = b) (p : Grand.Limit.IsConvex a.1) : 
    ∃ w : _ → Matrix (Fin ((inner R).n a)) (Fin (n a) × Fin (r + 1)) (Op (c.Λ m).L), size c m R b b ≤ Mx.rk (∑ j, (inner R).on c m a b (fun _ => z j) * w j) := by
  have j (i) : Joins a b fun _ : I => (z i).1 := ⟨p, e ▸ p.add conv, fun _ => eq_sub_of_add_eq' e ▸ h.mem i⟩
  have fix (i) : QuaternionForms.move T.free (fun _ : I => (z i).1) = fun _ => (z i).1 := (exists_move_eq ..).choose_spec.trans (funext fun _ => smul_center ..)
  have l := N.le_of_onto (R a p).1.1 (R b (j 0).2).1.1 (fun i => ((j i).isFree T o).maps M) (fun v pos => top_unique fun y _ => by
    obtain ⟨y, rfl⟩ := L.lim_surjective y
    have onto := h.spans (a := a + o + T.deg v) (b := b + o + T.deg v) reg (by rw [add_sub_right_comm]; exact k.add (T.isConvex pos)) conv (by rw [← e]; abel)
    choose x sum using fun q => (Submodule.mem_iSup_finset_iff_exists_sum _ (y q)).1 (((Finset.sup_eq_iSup ..).symm.trans ((Finset.sup_univ_eq_iSup _).trans onto)).ge trivial)
    choose u eq using fun q i => (x q i).2
    rw [← funext sum, ← Finset.sum_fn, map_sum]
    refine Submodule.sum_mem_iSup fun i => ⟨L.lim _ (u · i), (Maps.lim_lim ..).trans (congrArg _ (funext fun q => .trans ?_ (eq q i)))⟩
    change M.act _ _ (Y.all.of (b + o + T.deg v - (a + o + T.deg v)) (QuaternionForms.move T.free (fun _ : I => (z i).1) q)) _ = _
    rw [fix, show b + o + T.deg v - (a + o + T.deg v) = f by rw [← e]; abel]) c m
  have const {k} (x : Matrix (Fin k) (Fin k) (Up Y.C)) : N.Local (x.map (emb _ (Up F))) := fun _ _ => N.mem_ring.2 (N.isLocal (N.order.const _))
  have val (i) : N.on c m (NearSectionPair.mat (R a p).1.1 (R b (j 0).2).1.1 (((j i).isFree T o).maps M)) =
      N.on c m ((R b (j 0).2).V.map (emb _ (Up F))) * N.on c m ((R a p).mat (R b (j 0).2) fun _ => z i) * N.on c m ((R a p).U.map (emb _ (Up F))) := by
    have loc : N.Local _ := (Row.mat_mem (R a p) (R b (j 0).2) (j i) · · |>.1)
    rw [← Link.on_mul c m (const _) loc, ← Link.on_mul c m ((const _).mul loc) (const _)]
    simp only [Row.mat, ← Matrix.mul_assoc, ← Matrix.map_mul, Row.inv, sec_eq _ _ ((j i).isFree T o)]; rw [Matrix.mul_assoc, ← Matrix.map_mul, Row.inv, one_mat, NearSectionPair.mat_one]
  obtain ⟨w, k⟩ := exists_sum val
  exact ⟨w, (size_eq c m R _).trans_le (l.trans (k.trans_eq (congrArg _ (Finset.sum_congr rfl fun i _ => congrArg (fun x => Matrix.map x (c.loc m) * w i) (ι_act R (j i)).symm))))⟩

theorem size_pencil [∀ a, Module.Finite Y.Cᵐᵒᵖ (M.obj a)] (reg : IsRegular M) (base : Grand.Limit.IsConvex o.1) {z : Fin 2 → _} {δ : Deg H} (h : Divides Y z f δ) (conv : Grand.Limit.IsConvex f.1) (p : Grand.Limit.IsConvex a.1) :
    size c m R a a + size c m R (a + f + f) (a + f + f) = 2 * size c m R (a + f) (a + f) := by
  have t {a : Deg H} (k) := size_eq c m R k ▸ (R a k).generates.tendsto_dim (R a k).1.1
  refine tendsto_nhds_unique (((t p).add (t ((p.add conv).add conv))).congr fun k => ?_) ((t (p.add conv)).const_mul 2)
  have := h.pencil (a := a + o + T.deg (k, k)) reg ((p.add base).add (T.isConvex (v := (k, k)) ⟨k.cast_nonneg, k.cast_nonneg⟩)) conv
  simp only [add_right_comm _ f o, add_right_comm _ f (T.deg _)]; rw [← add_div, this, mul_div_assoc]

end FormsAsCovers.Summit.Prime.Yoneda.Sites
