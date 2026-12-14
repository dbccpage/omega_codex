import { SignIn } from "@clerk/nextjs";

// Legacy /login path from the original site; same sign-in as /sign-in.
export default function LoginPage() {
  return (
    <div className="flex justify-center px-4 py-12">
      <SignIn path="/login" />
    </div>
  );
}
