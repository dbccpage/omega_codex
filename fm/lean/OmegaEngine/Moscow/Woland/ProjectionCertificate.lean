/-! A Woland projection certificate: consequences of supplied finite laws. W-RUN does not execute this certificate. -/
set_option autoImplicit false
namespace OmegaEngine.Moscow.Woland

universe u v

structure ProjectionCertificate (X : Type u) (Y : Type v) where
  D : Y → X
  E : X → Y
  N : X → X
  zeroX : X
  zeroY : Y
  decomposition : ∀ x, x = D (E x)
  idempotent : ∀ x, N (N x) = N x
  killsImage : ∀ y, N (D y) = zeroX
  classInvariant : ∀ x z, N x = N z → N (D (E x)) = N (D (E z))
  imageKernel : ∀ x, N x = x ↔ E x = zeroY

def certificateCorrect {X : Type u} {Y : Type v}
    (c : ProjectionCertificate X Y) : Prop :=
  (∀ x, c.N (c.N x) = c.N x) ∧
  (∀ y, c.N (c.D y) = c.zeroX) ∧
  (∀ x z, c.N x = c.N z → c.N (c.D (c.E x)) = c.N (c.D (c.E z)))

theorem projection_certificate_correct {X : Type u} {Y : Type v}
    (c : ProjectionCertificate X Y) : certificateCorrect c := by
  exact ⟨c.idempotent, c.killsImage, c.classInvariant⟩

theorem certificateCorrect_is_not_existence_claim {X : Type u} {Y : Type v}
    (c : ProjectionCertificate X Y) :
    certificateCorrect c → certificateCorrect c := by intro h; exact h

end OmegaEngine.Moscow.Woland
