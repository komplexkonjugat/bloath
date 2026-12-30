/* One SysV call. Pass raw words through both argument classes so no
   host floating operation can quiet a NaN before or after the call. */
.text
.globl probe
.type probe,@function
probe:
    push %rbp
    push %rbx
    push %r12
    push %r13
    push %r14
    push %r15
    sub $24, %rsp
    mov %rsp, (%rsp)
    mov %r8d, 8(%rsp)
    mov %rdi, %rax
    mov %esi, %edi
    mov %edx, %esi
    mov %ecx, %edx
    movd %edi, %xmm0
    movd %esi, %xmm1
    mov $-11, %rbp
    mov $-22, %rbx
    mov $-33, %r12
    mov $-44, %r13
    mov $-55, %r14
    mov $-66, %r15
    call *%rax
    cmp %rsp, (%rsp)
    jne .Lbad
    cmp $-11, %rbp
    jne .Lbad
    cmp $-22, %rbx
    jne .Lbad
    cmp $-33, %r12
    jne .Lbad
    cmp $-44, %r13
    jne .Lbad
    cmp $-55, %r14
    jne .Lbad
    cmp $-66, %r15
    jne .Lbad
    cmpl $0, 8(%rsp)
    je .Ldone
    movd %xmm0, %eax
.Ldone:
    add $24, %rsp
    pop %r15
    pop %r14
    pop %r13
    pop %r12
    pop %rbx
    pop %rbp
    ret
.Lbad:
    ud2
.size probe,.-probe
.section .note.GNU-stack,"",@progbits
