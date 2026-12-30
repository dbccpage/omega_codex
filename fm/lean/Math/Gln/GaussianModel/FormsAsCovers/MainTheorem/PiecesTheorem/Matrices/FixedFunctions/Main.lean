import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.BoundedDegrees
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.InnerMatrices

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology MulOpposite Model Model.Over NearSectionPair
open Grand.Limit (Divisors)

local notation "I" => ℕ × ℕ × ℕ

variable {F P : Type} [OpField F] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F] {a b o : Deg H} {M : Y.Mod H}
  {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {s t : I → Y.Ring} {x : Up F} {ε : ℝ}

theorem Exchange.eventually_still {K : Type} [OpField K] [Consts K F] (S : Exchange K F) {x : ℕ → F} {J} (h : ∀ ρ > 0, ∃ n, ∀ η > 0, ∀ᶠ l in atTop, S.IsNear n ρ η (still J (x l))) :
    ∀ᶠ ℓ in slow, S.IsMirrored (QuaternionForms.move J (mk₃ fun q => x (ℓ q))) := by
  filter_upwards [S.eventually_isMirrored h, along_eq (x := (still J <| x ·)) (a := fun l _ => QuaternionForms.move J (x l)) (.of_forall fun l => (still_apply J (x l)).symm)] with ℓ k e
  rw [e] at k
  rwa [← map_move J (mk₃ : (I → F) →+* _) (fun g a => (smul_mk₃ g a).symm), show QuaternionForms.move J (fun q => x (ℓ q)) = fun q => QuaternionForms.move J (x (ℓ q)) from
    funext fun q => map_move J (fun a : I → F => a q) (fun _ _ => rfl) _]

namespace NearSectionPair.Trivial
variable (R : T.Trivial L) (h : T.IsEven L)
include R h

theorem eventually_slow (big : 0 < X.vol (T.deg 1)) {D} (c : Grand.Limit.IsConvex D) {x : ℕ → F} (m : ∀ l, x l ∈ S.fixedElements T.reserved) (t : Tendsto (T.ι <| x ·) atTop (Y.nearby D))
    {J : Site ↪ Site} (off : Disjoint (.range J) T.reserved) : ∀ᶠ ℓ in slow, S.IsMirrored (QuaternionForms.move J (mk₃ fun q => x (ℓ q))) :=
  S.eventually_still fun _ p => (R.eventually_isNear h big c p).imp fun _ k η p => (t.eventually (k η p)).mono fun l k => k (x l) (m l) rfl J off

theorem jets_eq {D : ℝ} {y : Y.flat.Fn} {z : Up F} (j : R.Jets (D, D) (Free.act L · · y) z) (w : y ∈ Y.wideSec (T.deg (D, D))) (off : Lies T.reservedᶜ y) (m : S.IsMirrored x) (e : up T.ι x = y) : x = z := by
  have one := (R.jets_one j.1).standard h (Y.wide.one (T.nonneg j.1)) (.of_fixed smul_one)
  have two := j.standard h w off
  exact one.eq_self two j.1.1 m e

end NearSectionPair.Trivial

theorem rk_error_le {K E : Type} [OpField K] [OpField E] (φ : K →+* E) (e : ∀ x, ‖φ x‖ = ‖x‖) {k l} (U : Matrix (Fin l) (Fin l) K) (V : Matrix (Fin k) (Fin k) K)
    (s t : Matrix (Fin l) (Fin k) K) {x : K} (c : ∀ i j, Commute (V i j) x) : Mx.rk (op (φ x) • (U * s * V).map φ - (U * t * V).map φ) ≤ Mx.rk (op x • s - t) := by
  refine le_trans (le_of_eq (.trans (congrArg _ ?_) (Mx.rk_map (φ := φ) e _))) ((Mx.rk_mul_le_left _ V).trans (Mx.rk_mul_le_right U _))
  rw [Matrix.mul_sub, Matrix.sub_mul]
  refine Matrix.ext fun i j => .trans (congrArg (· - _) ((φ.map_mul ..).symm.trans (congrArg _ ?_))) (φ.map_sub ..).symm
  simp [Matrix.mul_apply, Finset.sum_mul, mul_assoc, (c ..).eq]

namespace Sites
variable {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {n : Deg H → ℕ} (R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L (a + o) (n a))

theorem rk_error (p : Joins a b s) (q : Joins a b t) (x) : Mx.rk (op (N.Φ (QuaternionForms.move T.free x)) • ((inner R).act a b s).map A.ι - ((inner R).act a b t).map A.ι) ≤
    Mx.rk (op (QuaternionForms.move T.free x) • sec (R a p.1).1 (R b p.2).1 (QuaternionForms.move T.free s) - sec (R a p.1).1 (R b p.2).1 (QuaternionForms.move T.free t)) := by
  rw [ι_act R p, ι_act R q]
  exact rk_error_le N.Φ N.norm_Φ _ _ _ _ fun i j => Apart.commute ⟨_, (emb _ (Up F)).lies_iff.2 ((R a p.1).lies i j).2.1, lies_off T.off_free x⟩

theorem act_mirrored (c : Grand.Limit.IsConvex (b - a).1) (p : Joins a b s) (q : Joins a b t) (m : S.IsMirrored (QuaternionForms.move T.free x)) (e : Y.seq s * up T.ι x = Y.seq t) :
    op (N.Φ (QuaternionForms.move T.free x)) • ((inner R).act a b s).map A.ι = ((inner R).act a b t).map A.ι := by
  refine sub_eq_zero.1 (Mx.rk_eq_zero.1 (le_antisymm ((rk_error R p q x).trans ?_) (Mx.rk_nonneg _)))
  rw [sec_mirrored _ _ (by rwa [add_sub_add_right_eq_sub]) (p.isFree ..) (q.isFree T o) m (lies_off T.off_free x), sub_self, Mx.rk_zero]
  rw [map_move _ Y.seq seq_smul, map_move _ Y.seq seq_smul, map_move _ (up T.ι) (OpHom.map_smul' _), ← e]; exact ((moveHom T.free).map_mul ..).symm

theorem exists_act_le (cont : ∀ a, IsContinuous L a) (k : Grand.Limit.IsConvex a.1) (l : Grand.Limit.IsConvex b.1) (c : Grand.Limit.IsConvex (b - a).1) (p : 0 < ε) :
    ∃ ρ > 0, ∀ D, ∃ η > 0, ∀ ⦃x s t⦄, Joins a b s → Joins a b t → S.IsNear D ρ η (QuaternionForms.move T.free x) → ‖Y.seq s * up T.ι x - Y.seq t‖ ≤ η →
      Mx.rk (op (N.Φ (QuaternionForms.move T.free x)) • ((inner R).act a b s).map A.ι - ((inner R).act a b t).map A.ι) ≤ ε := by
  obtain ⟨ρ, z, h⟩ := exists_sec_le (R a k).1 (R b l).1 (by rwa [add_sub_add_right_eq_sub]) (fun _ _ => cont _) p
  refine ⟨ρ, z, fun D => (h D).imp fun η => .imp_right fun h x s t p q m e => (rk_error R p q x).trans (h (p.isFree ..) (q.isFree ..) m (lies_off T.off_free x) ?_)⟩
  rw [map_move _ Y.seq seq_smul, map_move _ Y.seq seq_smul, map_move _ (up T.ι) (OpHom.map_smul' _)]
  rwa [← norm_hom (moveHom T.free), map_sub, map_mul] at e

end FormsAsCovers.Summit.Prime.Yoneda.Sites
